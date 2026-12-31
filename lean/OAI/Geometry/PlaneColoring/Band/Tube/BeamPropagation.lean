module

public import OAI.Geometry.PlaneColoring.Band.Tube.PartialConstraints

/-!
# Tube beam propagation

Extend a partial scene to a full beam (port tuple) at a fixed
epoch. A recursive extension adds any desired next corner;
if both endpoints of a bar are fixed we can use pair restrictions.

`entry` is the hearing challenge: pick an edge mark (or gate)
to anchor the square; the original ray must receive a vote there.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Tube
open Pipes Book Angular SIMD

variable {H : Cover} {s : Score H} {d : Tree}

structure Request where
  e : Epoch
  m : Corners
  c : Scene
  v : Bool
  t : BarId
  y : RayId
deriving Repr, Inhabited, DecidableEq, Codec

def bit (m : Corners) (i : Ix) : Bool := m.getLsbD i.toNat
def single (i : Ix) : Corners := if i == 0 then 1 else if i == 1 then 2 else if i == 2 then 4 else 8

lemma bit_single : ∀ i j, bit (single i) j = (i == j) := by decide

def empty (e : Epoch) (u : SqId) : Request :=
  ⟨e,0,.tabulate u (fun _ => ⟨0,0⟩),false,0,0⟩

def Request.set (x : Request) (i : Ix) (b : Port) : Request :=
  {x with m := x.m ||| single i
          c := .tabulate x.c.sq (fun j => if i == j then b else x.c.port j)}

def Fits (x : Request) (k : Scene) : Prop :=
  k.sq = x.c.sq ∧ ∀ i, bit x.m i → k.port i = x.c.port i

lemma fits_empty (e : Epoch) (k : Scene) : Fits (empty e k.sq) k :=
  ⟨rfl, fun _ h => False.elim (by simp [empty, bit] at h)⟩

lemma Fits.set {x : Request} {k : Scene} (h : Fits x k) {i : Ix} {b : Port}
    (he : k.port i = b) : Fits (x.set i b) k := by
  refine ⟨h.1, fun j hj => ?_⟩
  have lem : bit (x.set i b).m j = (bit x.m j || i == j) := by
    rw [← bit_single]
    simp [Request.set, bit]
  rw [lem] at hj
  by_cases hij : i = j
  · subst j; simp [Request.set, he]
  simp [hij] at hj
  simpa [Request.set, hij] using h.2 j hj

variable [Sound] [Census s]
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (n : CanonicalCosets)

def Assign (x : Request) : Prop :=
  ∃ k : Scene, Fits x k ∧ Square.Full A p n x.e k ∧
    (form A k.sq → x.v → Vote A p x.t k x.y)

lemma assign_any (x : Request) :
    Assign A p n x → Square.Any A s x.c.sq := by
  rintro ⟨_, h, f, -⟩
  rw [← h.1]
  exact Square.full_any A p n _ _ f

lemma assign_idx (x : Request) (i : Ix) :
    Assign A p n x → bit x.m i → Square.reached A x.c.sq i →
      Square.One A p n x.e x.c.sq i (x.c.port i) := by
  rintro ⟨_, h, f, -⟩ hi
  rw [← h.1, ← h.2 i hi]
  exact Square.full_one A p n _ _ _ f

lemma assign_edge (x : Request) (i j : Ix) :
    Assign A p n x → bit x.m i → bit x.m j →
      Square.reached A x.c.sq i → Square.reached A x.c.sq j →
      Square.Two A p n x.e x.c.sq i (x.c.port i) j (x.c.port j) := by
  rintro ⟨_, h, f, -⟩ hi hj
  rw [← h.1, ← h.2 i hi, ← h.2 j hj]
  exact Square.full_two A p n _ _ _ _ f

lemma assign_next (x : Request) (i j : Ix) :
    Assign A p n x → ∃ b,
      (bit x.m i → Square.reached A x.c.sq i → Square.reached A x.c.sq j →
       Square.Two A p n x.e x.c.sq i (x.c.port i) j b) ∧
      Assign A p n (x.set j b) := by
  rintro ⟨k, h, f, v⟩
  refine ⟨k.port j, fun hi => ?_, ⟨_, h.set rfl, f, v⟩⟩
  rw [← h.1, ← h.2 i hi]
  exact Square.full_two A p n _ _ _ _ f

lemma assign_part (x : Request) (m : Corners) :
    Assign A p n x → form A x.c.sq → m &&& x.m = m →
      (Part A p m (retain m x.c) false 0 0) ∧
      (x.v → Part A p m (retain m x.c) true x.t x.y) := by
  rintro ⟨k, h, f, v⟩ hf hm
  rw [← h.1] at hf
  have g := enter A p n _ _ f hf
  suffices he : retain m k = retain m x.c from
    ⟨⟨k,he,g,by simp⟩, fun hx => ⟨k,he,g,fun _ => v hf hx⟩⟩
  have decode : ∀ m : Corners, ∀ i : Ix,
      ((m.extractLsb' i.toNat 1 == 1) = true) → bit m i := by decide
  have eq (i : Ix) (hi : (m.extractLsb' i.toNat 1 == 1) = true) :
      k.port i = x.c.port i := by
    refine h.2 i ?_
    have b := decode m i hi
    rw [← hm] at b
    simp only [bit, BitVec.getLsbD_and, Bool.and_eq_true] at b
    exact b.2
  simp only [retain, Scene.mk.injEq]
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · split; exact eq 0 ‹_›; rfl
  · split; exact eq 1 ‹_›; rfl
  · split; exact eq 2 ‹_›; rfl
  · split; exact eq 3 ‹_›; rfl

def Request.lessen (x : Request) (m : Corners) : Request :=
  { x with m, c := .tabulate x.c.sq (fun i => if bit m i then x.c.port i else ⟨0,0⟩) }

lemma assign_less (x : Request) (m : Corners) :
    Assign A p n x → m &&& x.m = m →
      (Assign A p n {(x.lessen m) with v:=false, t:=0, y:=0}) ∧
      Assign A p n (x.lessen m) := by
  rintro ⟨k,h,f,v⟩ hm
  suffices he : Fits (x.lessen m) k from
    ⟨⟨_,he,f,by simp⟩, ⟨_,he,f,v⟩⟩
  refine ⟨h.1, fun i b => ?_⟩
  change bit m i = true at b
  simp only [Request.lessen]
  have bx : bit x.m i := by
    rw [← hm] at b
    simp only [bit, BitVec.getLsbD_and, Bool.and_eq_true] at b
    exact b.2
  simpa [b] using h.2 i bx

variable [d.Good] [CanonicalCosets.Good d n]

lemma start_one (e u i b) :
    Square.One A p n e u i b →
      Assign A p n ((empty e u).set i b) := by
  intro h
  obtain ⟨k,rfl,rfl,hk⟩ := Square.one_extend A p n _ _ _ _ h
  exact ⟨_, (fits_empty ..).set rfl, hk, by simp [Request.set, empty]⟩

lemma start_two (e u i b j a) :
    Square.Two A p n e u i b j a →
      Assign A p n (((empty e u).set i b).set j a) := by
  intro h
  obtain ⟨k,rfl,rfl,rfl,hk⟩ := Square.two_extend A p n _ _ _ _ _ _ h
  exact ⟨_, ((fits_empty ..).set rfl).set rfl, hk, by simp [Request.set, empty]⟩

def arrived (d : Tree) (k : Link) (y : RayId) (e : Epoch) (t : BarId)
    (use₀ use₁ : Bool) : Request :=
  let b := A.bar t
  let x := empty e b.sq
  let x := if use₀ then x.set (b.ix false) (Square.into d n b false (k.port false)) else x
  let x := if use₁ then x.set (b.ix true) (Square.into d n b true (k.port true)) else x
  {x with t, y, v := true}

def anchorOK (d : Tree) (k : Link) (m : EdgeMark) : Bool :=
  (edgeParams A w d).mark k m
def anchorHit (d : Tree) (k : Link) (m : EdgeMark) (x : RayId) : Bool :=
  (edgeParams A w d).hit k m x

variable [A.Correct] [A.Good s]

lemma entry (k : Link) (y : RayId) (m : EdgeMark) (e : Epoch) (use₀ use₁ : Bool) :
    (edgeSetup A p w).Sym k y →
    ∃ (x : RayId) (t : BarId),
      (edgeSetup A p w).Sym k x ∧
      t.ult A.nb ∧
      (A.bar t).o.r = false ∧
      (A.bar t).y = x ∧
      (anchorOK A w d k m → anchorHit A w d k m x) ∧
      ((use₀ → d.front e (k.port false).i) →
       (use₁ → d.front e (k.port true).i) →
       Assign A p n (arrived A n d k y e t use₀ use₁)) := by
  let E := edgeSetup A p w
  rintro ⟨c,a,hc,rfl⟩
  have ex : ∃ b, anchorOK A w d k m → anchorHit A w d k m (E.read c b) := by
    subst k
    by_cases h : anchorOK A w d (E.key c) m
    · obtain ⟨b,hb,-⟩ := E.mark_ok c m h
      exact ⟨b, fun _ => hb⟩
    exact ⟨0, fun h' => (h h').elim⟩
  obtain ⟨b,hb⟩ := ex
  obtain ⟨t,z,ht,hr,hx,hz,f,h₀,h₁,hv⟩ :=
    hearing A p w n k _ _ _ e ⟨c,a,b,hc,rfl,rfl,rfl⟩
  refine ⟨_,t,⟨c,b,hc,rfl⟩,ht,hr,hx,hb, ?_⟩
  have ff : Fits (empty e (A.bar t).sq) z := hz ▸ fits_empty e z
  intro hf₀ hf₁
  cases use₀ <;> cases use₁ <;> refine ⟨z, ?_, f, fun h _ => hv h⟩
  · exact ff
  · exact ff.set (h₁ (hf₁ rfl)).symm
  · exact ff.set (h₀ (hf₀ rfl)).symm
  · exact (ff.set (h₀ (hf₀ rfl)).symm).set (h₁ (hf₁ rfl)).symm

end OAI.Geometry.PlaneColoring.Band.Tube
