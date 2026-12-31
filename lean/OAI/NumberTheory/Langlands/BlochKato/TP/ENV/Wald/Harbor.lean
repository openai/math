module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.CapRead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tuner
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Port.Refit

/-!
# Inverting the knot

Package a port with its reading. The inverse knot is our insertion
map (Laurent entry). Two conditions on a meromorphic map, due to
how knot naturality is stated: bounded for meromorphic topologies,
and synced with curve map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

/-!
## Slot to cap squares

The two elementary conditions for applying knot naturality.
-/

section

open Studio DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {S T U : List (ℝ →+o D)} {k j p : Set D} {a b c : D}

structure Tow (m : F.slot k a ⟶d G.slot j b)
    (f : F.cap S k a ⟶d G.cap T j b) : Prop where
  slot : ∀ x, f.f ((F.slotCap S k a).f x) = (G.slotCap T j b).f (m.f x)
  cont : ∀ w (n : 0 ≤ w), ∃ z, ∃ n' : 0 ≤ z,
      ∀ x, (F.capEval S k a z n').f x = 0 →
      (G.capEval T j b w n).f (f.f x) = 0

namespace Tow

lemma comp {m f} (h : Tow (G := H) (j := p) (T := U) (b := c)
    (F := G) (k := j) (S := T) (a := b) m f)
    {n g} (i : Tow (F := F) (k := k) (S := S) (a := a)
      (G := G) (j := j) (T := T) (b := b) n g) :
    Tow (m.comp n) (f.comp g) where
  slot x := by rw [Hom.comp_f, LinearMap.comp_apply, i.slot, h.slot]; rfl
  cont w nn := by
    obtain ⟨v,nv,hv⟩ := h.cont w nn
    obtain ⟨z,nz,hz⟩ := i.cont v nv
    exact ⟨z,nz,fun _ e => hv _ (hz _ e)⟩

lemma route (i : F.To k a j b) (w : F.CapTo S k a T j b) : Tow i.map w.map where
  slot := w.map_slot i
  cont z nz := by
    obtain ⟨v,nv,hv⟩ := w.step z nz
    exact ⟨v,nv,fun x e => by rw [w.eval_map nv nz hv,e,map_zero]⟩

lemma up (S k) (l : a ≤ b) :
    Tow (F.up k l) (F.capUp S k l) := route ..

lemma op (f : F.Op G k c) (S) (l : a+c ≤ b) :
    Tow (f.map l) (f.capMap S l) where
  slot := f.capMap_slot S l
  cont z nz := ⟨z,nz,fun x e => by rw [Fabric.Op.capEval_map,e,map_zero]⟩

lemma diag (f : F.Op G k 0) (S a) :
    Tow (f.diag a) (f.capDiag S a) := op f _ _

lemma down (W : Warp R D) {m n : ℕ} (i : m ≤ n) (S k a) :
    Tow ((W.slot k a).down i) ((W.cap S k a).down i) where
  slot := (W.slotCap S k a).down_f i
  cont z nz := ⟨z,nz,fun x e => by rw [W.capEval_down,e,map_zero]⟩

end Tow

end

/-!
## Inverting the knot
-/

section

open Studio Local CMP Function
open scoped DC

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {C C' : Curve R} {Z Z' : DC R}
  {F F' : Fabric R (Paint K)} {k k' : Set (Paint K)}
  {s s' : Finset ℕ} {i i' : ℕ}
  {σ : C.A →ₗ[R] Z} {σ' : C'.A →ₗ[R] Z'}

structure Harbor (F : Fabric R (Paint K)) (k : Set (Paint K))
    (s : Finset ℕ) (i : ℕ) (C : Curve R) (σ : C.A →ₗ[R] Z) where
  port : Port F k Z s i
  fil : C.Fil
  read : port.raft.On fil σ

lemma lined (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (i : ℕ) {u : Tuner} {v} (hv : u.v = v) (d : Holes) :
    Port.Lined i v (-drip K i d) (d v) (u.trig K i) u.gain where
  pos := u.pos
  scale r := by rw [Tuner.trig_eq,drip_single,hv]
  exact := ⟨_,rfl,rfl⟩

namespace Harbor

variable (h : Harbor F k s i C σ)
  (h' : Harbor F' k' s' i' C' σ')
  (v : VPlace) (a : Paint K) (t : ℝ) (e : ℝ →+o Paint K) (g : ℝ)

abbrev knot := h.port.knot h.fil σ v a t e g

/-- Meromorphic arrow compatibility. -/
structure Link (α : Z ⟶d Z') (A : C.Hom C') : Prop where
  sync : Raft.Sync h.fil h'.fil σ σ' α A
  bd : h.port.raft.Bound h'.port.raft α

lemma refl : h.Link h Z.id (.id C) where
  sync := ⟨fun _ t => ⟨t,fun _ p => p⟩,fun _ => rfl⟩
  bd _ t := ⟨t,fun _ p => p⟩

variable {h h'} in
lemma Link.trans
    {C'' : Curve R} {Z'' : DC R} {F'' : Fabric R (Paint K)} {k'' s'' i''}
    {σ'' : C''.A →ₗ[R] Z''} {h'' : Harbor F'' k'' s'' i'' C'' σ''}
    {α β A B} (p : Link h h' α A) (q : Link h' h'' β B) :
    Link h h'' (β.comp α) (B.comp A) where
  sync := {
    awake := by
      intro v t
      obtain ⟨u,e⟩ := q.sync.awake v t
      obtain ⟨z,d⟩ := p.sync.awake v u
      exact ⟨z,fun _ h => e (d h)⟩
    stamp := by
      intro x
      rw [DC.Hom.comp_f,LinearMap.comp_apply,p.sync.stamp,q.sync.stamp]
      rfl }
  bd v t := by
    obtain ⟨u,e⟩ := q.bd v t
    obtain ⟨z,d⟩ := p.bd v u
    exact ⟨z,fun _ h => e (d h)⟩

open Classical in
/-- Totalized entry. -/
def enter : (F.cap [e] k a).cycles 0 →ₗ[R] C.L v :=
  if l : Port.Lined i v a t e g then (h.fil.tail v t).subtype ∘ₗ
    (LinearEquiv.ofBijective (h.knot v a t e g) (Port.knot_bijective h.read l)).symm.toLinearMap
  else 0

variable {v a t e g} (l : Port.Lined i v a t e g)
include l

lemma knot_bij : Bijective (h.knot v a t e g) := Port.knot_bijective h.read l

lemma enter_knot (y) : h.enter v a t e g (h.knot v a t e g y) = y.val := by
  rw [enter,dite_eq_left l]
  let f := LinearEquiv.ofBijective _ (h.knot_bij l)
  exact congrArg Subtype.val (f.symm_apply_apply y)

lemma injective : Injective (h.enter v a t e g) := by
  rw [enter,dite_eq_left l]
  exact Subtype.val_injective.comp (LinearEquiv.injective _)

lemma range : (h.enter v a t e g).range = h.fil.tail v t := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (h.knot_bij l).2 x
    rw [h.enter_knot l]; exact y.prop
  · exact fun hz => ⟨_,h.enter_knot l ⟨z,hz⟩⟩

variable {h h'}

omit l in
theorem Link.push {α A} (p : h.Link h' α A)
    {a' t' e' g'} (l : Port.Lined i v a t e g) (l' : Port.Lined i' v a' t' e' g')
    {m : F.slot k a ⟶d F'.slot k' a'}
    {f : F.cap [e] k a ⟶d F'.cap [e'] k' a'}
    (w : Tow m f) (fits : h.port.Fits h'.port α m)
    (x) :
    h'.enter v a' t' e' g' (f.cycles 0 x) = A.loc v (h.enter v a t e g x) := by
  obtain ⟨y,rfl⟩ := (h.knot_bij l).2 x
  let z : h'.fil.tail v t' := ⟨A.loc v y.val,
    Port.knot_tail h.read l h'.read l' p.sync p.bd fits y.prop⟩
  have e : f.cycles 0 (h.knot _ _ _ _ _ y) = h'.knot v a' t' e' g' z :=
    Subtype.ext (Port.knot_map h.read l h'.read l' p.sync p.bd fits f w.slot w.cont y z rfl)
  rw [e,h.enter_knot l,h'.enter_knot l']

end Harbor

end

/-!
## Single-place toll and the paid port adjustment
-/

section

open Studio Local CMP Function
open scoped DC

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {C C' : Curve R} {Z Z' : DC R}
  {F F' : Fabric R (Paint K)} {k k' : Set (Paint K)}
  {s s' : Finset ℕ} {i i' : ℕ}
  {σ : C.A →ₗ[R] Z} {σ' : C'.A →ₗ[R] Z'}

namespace Harbor

/-- Two readings at the same root after a unary-place modification. -/
structure Change (h : Harbor F k s i C σ) (h' : Harbor F' k' s i C σ) (w : VPlace) :
    Prop where
  fwd : h.Link h' Z.id (.id C)
  rev : h'.Link h Z.id (.id C)
  off {v : VPlace} (ne : v ≠ w) (t) : h.fil.tail v t = h'.fil.tail v t

namespace Change

variable {h : Harbor F k s i C σ} {h' : Harbor F' k' s i C σ} {w : VPlace}

lemma mer (c : h.Change h' w) {V : Finset VPlace} (m : w ∈ V) :
    h.fil.mer V = h'.fil.mer V := by
  ext z; rw [Curve.Fil.mem_mer, Curve.Fil.mem_mer]
  apply forall_congr'; intro v; apply forall_congr'; intro n
  rw [c.off (ne_of_mem_of_not_mem m n).symm]

lemma of_fares {a : ℝ} (j : h.port.Joined) (j' : h'.port.Joined)
    {fee : Paint K} (p : fee = drip K i (Finsupp.single w a))
    (f : h.port.Fare h'.port Z.id fee) (g : h'.port.Fare h.port Z.id fee)
    (r : Raft.Retest h.fil h'.fil σ) :
    h.Change h' w where
  fwd := ⟨r.go,f.bound j' j'⟩
  rev := ⟨r.back,g.bound j j⟩
  off {v} ne t := by
    subst fee
    let e := (Finsupp.single v t : Holes)
    let d := e + Finsupp.single w a
    have eq : drip K i d - drip K i e - drip K i (Finsupp.single w a) = 0 := by
      unfold d; rw [map_add]; abel
    have z : d v = t := by simp [d,e,ne.symm]
    have y : e v = t := by simp [e]
    apply le_antisymm
    · have hh := f.moves j' (d:=d) (e:=e) (by rw [eq]; exact h'.port.gain_zero) v
      rw [z,y] at hh
      exact r.go.tail h.read h'.read hh
    · have hh := g.moves j (d:=d) (e:=e) (by rw [eq]; exact h.port.gain_zero) v
      rw [z,y] at hh
      exact r.back.tail h'.read h.read hh

/-- Adjust a port, and retain the exact meromorphic carrier. -/
lemma adjust {a : ℝ} (j : h.port.Joined)
    {fee : Paint K} (p : fee = drip K i (Finsupp.single w a))
    {down : Port.Toll F' k' F k fee} {back : Port.Toll F k F' k' fee}
    (refit : Port.Refit s down back)
    (ok : (h.port.refit refit).raft.OK) (j' : (h.port.refit refit).Joined) :
    ∃ h' : Harbor F' k' s i C σ, h.Change h' w ∧
      ∀ d z, (h'.port.emb d).f z = (h.port.emb (d+fee)).f ((down d).f z) := by
  have f := h.port.refit_fare_back refit
  have g := h.port.refit_fare refit
  have o := h.port.retest h.read ok j j' f g
  exact ⟨⟨_,_,o.1⟩,of_fares j j' p f g o.2,fun _ _ => rfl⟩

end Change
end Harbor

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
