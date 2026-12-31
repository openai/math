module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ChartCaps

/-!
# Scalar polynomial formulas imply the cap package
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

variable [Quartic]

open scoped Classical

/-- Polynomial formulas sufficient on scalar references. -/
class Formulas where
  addP : Mat (Poly Bool)
  zP (n : ℤ) : Mat (Poly Unit)
  testP (n : ℕ) (x : DeckMod) : Poly Unit
  add {Q Q' x y} : IsRef x Q → IsRef y Q' →
    IsRef (x+y) (op addP (fun b => if b then Q' else Q))
  add_deg {R : Type} [CommRing R] [Algebra K0 R] (Q : Bool → Mat R) (i j) :
    Built (entries (Q false) ∪ entries (Q true)) 10 (op addP Q i j)
  z {Q x} (h : IsRef x Q) (n : ℤ) :
    IsRef (n • x) (op (zP n) (fun _ => Q))
  z_deg {R : Type} [CommRing R] [Algebra K0 R] (Q : Mat R) (n : ℤ) (i j) :
    Built (entries Q) (2*n.natAbs^2 + 1) (op (zP n) (fun _ => Q) i j)
  test {Q} {n : ℕ} (hn : 0 < n)
      {x} (hx : n • red x = 0) (h : IsRef x Q) (y) :
    subst (fun _ => Q) (testP n y) = if red x = y then 1 else 0
  test_deg {R : Type} [CommRing R] [Algebra K0 R] (Q : Mat R) (n : ℕ) (y) :
    Built (entries Q) (n^2) (subst (fun _ => Q) (testP n y))

open Formulas

variable [Formulas] {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S]
  {W Z : Type} [AddCommMonoid W] [AddCommMonoid Z] {X Y : Type}
  {G : Bridge W X R} {x y : X → P} {Q Q' : Mat R}

def addM (Q Q' : Mat R) := op addP (fun b => if b then Q' else Q)
def zM (n : ℤ) (Q : Mat R) := op (zP n) (fun _ => Q)

lemma Bridge.Reads.addM (h : G.Reads x Q) (h' : G.Reads y Q') :
    G.Reads (fun t => x t + y t) (addM Q Q') := by
  obtain ⟨q,hq,hx⟩ := h
  obtain ⟨q',hq',hy⟩ := h'
  refine ⟨fun t => Cap.addM (q t) (q' t), Scans.op ?_ _, fun t => Formulas.add (hx t) (hy t)⟩
  rintro (_|_)
  · exact hq
  · exact hq'

lemma Bridge.Reads.zM (h : G.Reads x Q) (n : ℤ) :
    G.Reads (fun t => n • x t) (zM n Q) := by
  obtain ⟨q,hq,hx⟩ := h
  exact ⟨fun t => Cap.zM n (q t), Scans.op (fun _ => hq) _, fun t => z (hx t) n⟩

@[ext]
structure Fiber (R : Type) [CommRing R] [Algebra K0 R] [f : Formulas] where
  caps : Mat R → Prop
  has : ∃ Q, caps Q
  valid : ∀ {Q}, caps Q → Valid Q
  same : ∀ {Q}, caps Q → ∀ Q', caps Q' ↔ Same Q Q'

namespace Fiber

variable {l l' : Fiber R}

def ofValid (h : Valid Q) : Fiber R where
  caps := Same Q
  has := ⟨_,h.same⟩
  valid s := by
    obtain ⟨_,_,_,_,r⟩ := h.extend s
    exact r.valid
  same s _ := ⟨Same.trans ⟨s.2,s.1⟩,s.trans⟩

lemma unique (h : l.caps Q) (h' : l'.caps Q) : l = l' := by
  apply Fiber.ext
  funext Q'
  exact propext ((same _ h _).trans (same _ h' _).symm)

def rep (l : Fiber R) := l.has.choose

lemma read_pair (h : l.caps Q) :
    ∃ (X : Type) (G : Bridge (Unit × Unit) X R) (x : X → P),
      G.Reads x l.rep ∧ G.Reads x Q :=
  (l.valid l.has.choose_spec).extend ((l.same l.has.choose_spec _).mp h)

def Speaks (G : Bridge W X R) (x : X → P) (l : Fiber R) : Prop :=
  ∃ Q, G.Reads x Q ∧ l.caps Q

lemma speaks (l : Fiber R) :
    ∃ (X : Type) (G : Bridge Unit X R) (x : X → P), Speaks G x l := by
  obtain ⟨q,hq⟩ := l.has
  obtain ⟨_,_,_,r⟩ := (l.valid hq).reads
  exact ⟨_,_,_,_,r,hq⟩

lemma Speaks.eq (h : Speaks G x l) (h' : Speaks G y l')
    (e : ∀ t, red (x t) = red (y t)) : l = l' := by
  obtain ⟨_,r,c⟩ := h
  obtain ⟨_,s,c'⟩ := h'
  exact unique ((l.same c _).mpr (r.same s e)) c'

lemma Speaks.fst (h : Speaks G x l) (H : Bridge Z Y R) :
    Speaks (G.pair H) (x ∘ Prod.fst) l := by
  obtain ⟨_,r,c⟩ := h; exact ⟨_,r.fst H,c⟩

lemma Speaks.snd (h : Speaks G x l) (H : Bridge Z Y R) :
    Speaks (H.pair G) (x ∘ Prod.snd) l := by
  obtain ⟨_,r,c⟩ := h; exact ⟨_,r.snd H,c⟩

instance : Add (Fiber R) where
  add l l' := ofValid (Q := addM l.rep l'.rep) (by
    obtain ⟨_,G,_,r⟩ := (l.valid l.has.choose_spec).reads
    obtain ⟨_,H,_,s⟩ := (l'.valid l'.has.choose_spec).reads
    exact ((r.fst H).addM (s.snd G)).valid)

lemma add_caps (h : l.caps Q) (h' : l'.caps Q') : (l+l').caps (addM Q Q') := by
  obtain ⟨_,G,_,r,r'⟩ := read_pair h
  obtain ⟨_,H,_,s,s'⟩ := read_pair h'
  exact ((r.fst H).addM (s.snd G)).same ((r'.fst H).addM (s'.snd G)) (fun _ => rfl)

lemma Speaks.add (h : Speaks G x l) (h' : Speaks G y l') :
    Speaks G (fun t => x t + y t) (l+l') := by
  obtain ⟨_,r,c⟩ := h
  obtain ⟨_,s,c'⟩ := h'
  exact ⟨_,r.addM s, add_caps c c'⟩

def scale (n : ℤ) (l : Fiber R) : Fiber R :=
  ofValid (Q := zM n l.rep) (by
    obtain ⟨_,_,_,r⟩ := (l.valid l.has.choose_spec).reads
    exact (r.zM n).valid)

lemma scale_caps (h : l.caps Q) (n : ℤ) : (scale n l).caps (zM n Q) := by
  obtain ⟨_,_,_,r,s⟩ := read_pair h
  exact (r.zM n).same (s.zM n) (fun _ => rfl)

lemma Speaks.scale (h : Speaks G x l) (n : ℤ) :
    Speaks G (fun t => n • x t) (scale n l) := by
  obtain ⟨_,r,c⟩ := h
  exact ⟨_,r.zM n,scale_caps c _⟩

def tors (x : DeckMod) : Fiber R :=
  ofValid ((exists_ref (red_surjective x).choose).choose_spec.valid.map (Algebra.ofId K0 R))

lemma tors_caps {x Q} (h : IsRef x Q) :
    (tors (red x)).caps (Q.map (algebraMap K0 R)) := by
  have p := (exists_ref (red_surjective (red x)).choose).choose_spec
  have a := (p.of_red (red_surjective _).choose_spec).projects.map (algebraMap K0 R)
  exact a.iff.mp (h.projects.map _)

lemma speaks_tors (G : Bridge W X R) (x) :
    Speaks G (fun _ => x) (tors (red x)) := by
  obtain ⟨_,h⟩ := exists_ref x
  exact ⟨_, G.reads_ref h,tors_caps h⟩

instance : Zero (Fiber R) := ⟨tors 0⟩
instance : Neg (Fiber R) := ⟨scale (-1)⟩

lemma speaks_zero (G : Bridge W X R) :
    Speaks G (fun _ => 0) 0 := by simpa using! speaks_tors G 0

instance : AddCommGroup (Fiber R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc l m n := by
    obtain ⟨_,G,_,a⟩ := l.speaks
    obtain ⟨_,H,_,b⟩ := m.speaks
    obtain ⟨_,J,_,c⟩ := n.speaks
    have a := (a.fst H).fst J
    have b := (b.snd G).fst J
    have c := c.snd (G.pair H)
    exact ((a.add b).add c).eq (a.add (b.add c)) (fun _ => by rw [add_assoc])
  zero_add l := by
    obtain ⟨_,G,_,a⟩ := l.speaks
    exact ((speaks_zero G).add a).eq a (fun _ => by rw [zero_add])
  add_zero l := by
    obtain ⟨_,G,_,a⟩ := l.speaks
    exact (a.add (speaks_zero G)).eq a (fun _ => by rw [add_zero])
  add_comm l m := by
    obtain ⟨_,G,_,a⟩ := l.speaks
    obtain ⟨_,H,_,b⟩ := m.speaks
    have a := a.fst H
    have b := b.snd G
    exact (a.add b).eq (b.add a) (fun _ => by rw [add_comm])
  neg_add_cancel l := by
    obtain ⟨_,G,_,a⟩ := l.speaks
    exact ((a.scale (-1)).add a).eq (speaks_zero G) (fun _ => by simp)

lemma scale_zsmul (l : Fiber R) (n : ℤ) : scale n l = n • l := by
  obtain ⟨_,G,_,a⟩ := l.speaks
  have e : scale 1 l = l := (a.scale 1).eq a (fun _ => by rw [one_smul])
  let f : ℤ →+ Fiber R := {
    toFun := fun n => scale n l
    map_zero' := (a.scale 0).eq (speaks_zero G) (fun _ => by rw [zero_smul])
    map_add' := fun m n => (a.scale _).eq ((a.scale m).add (a.scale n)) (fun _ => by rw [add_smul]) }
  change f n = _
  rw [← show f 1 = l from e, ← map_zsmul]
  simp

def torsHom : DeckMod →+ Fiber R where
  toFun := tors
  map_zero' := rfl
  map_add' x y := by
    let G := Bridge.free (fun _ : Unit => (0 : R))
    obtain ⟨x,rfl⟩ := red_surjective x
    obtain ⟨y,rfl⟩ := red_surjective y
    rw [← map_add]
    exact (speaks_tors G _).eq ((speaks_tors G x).add (speaks_tors G y)) (fun _ => rfl)

def push (f : R →ₐ[K0] S) (l : Fiber R) : Fiber S :=
  ofValid ((l.valid l.has.choose_spec).map f)

lemma push_caps (h : l.caps Q) (f : R →ₐ[K0] S) :
    (push f l).caps (Q.map f) := by
  obtain ⟨a,b⟩ := (l.same l.has.choose_spec _).mp h
  constructor
  · rw [← Matrix.map_mul,a]
  · rw [← Matrix.map_mul,b]

def pushHom (f : R →ₐ[K0] S) : Fiber R →+ Fiber S where
  toFun := push f
  map_zero' := by
    obtain ⟨q,h⟩ := exists_ref 0
    have tz {R : Type} [CommRing R] [Algebra K0 R] :
        (0 : Fiber R).caps (q.map (algebraMap K0 R)) :=
      by simpa using! tors_caps (R := R) h
    refine unique (push_caps tz f) ?_
    rw [Matrix.map_map, show ⇑f ∘ ⇑(algebraMap K0 R) = algebraMap K0 S from funext (f.commutes)]
    exact tz
  map_add' l m := by
    obtain ⟨q,h⟩ := l.has
    obtain ⟨q',h'⟩ := m.has
    refine unique (push_caps (add_caps h h') f) ?_
    have e : (addM q q').map f = addM (q.map f) (q'.map f) := by
      rw [addM,addM,map_op]
      congr 1
      funext b
      cases b <;> rfl
    rw [e]
    exact add_caps (push_caps h f) (push_caps h' f)

lemma test {x} (h : (tors x).caps Q) (y) {n : ℕ} (hn : 0 < n) (hx : n • x = 0) :
    subst (fun _ => Q) (testP n y) = if x = y then 1 else 0 := by
  obtain ⟨x,rfl⟩ := red_surjective x
  let G := Bridge.free (fun _ : Unit => (0 : R))
  obtain ⟨_,r,c⟩ := speaks_tors G x
  obtain ⟨q,hq,hr⟩ :=
    (r.fst _).also (((tors _).same c _).mp h) (G.scans_free Q)
  have hh := (G.pair _).polynomial
    (v := fun t (i : Unit × Vars) => q t i.2.1 i.2.2)
    (a := fun i => Q i.2.1 i.2.2) (fun i => hq ..) (testP n y)
  split
  · exact Bridge.eq _ hh (Bridge.one _) (fun t => by simpa [*] using! Formulas.test hn hx (hr t) y)
  · exact Bridge.eq _ hh (Bridge.zero ..) (fun t => by simpa [*] using! Formulas.test hn hx (hr t) y)

end Fiber

@[instance_reducible] def package : Package where
  Line R := Fiber R
  Caps Q l := l.caps Q
  tor _ := Fiber.torsHom
  map := Fiber.pushHom
  exists_caps := Fiber.has
  valid_iff _ := ⟨fun h => ⟨Fiber.ofValid h, h.same⟩, fun ⟨l,h⟩ => l.valid h⟩
  caps_iff := Fiber.same _
  unique := Fiber.unique
  map_caps := Fiber.push_caps
  ref_caps := Fiber.tors_caps
  trace_eq := by
    intro R _ _ Q x h
    obtain ⟨_,_,_,r⟩ := (x.valid h).reads
    exact r.trace
  sandwich := by
    intro R _ _ Q x h
    obtain ⟨_,_,_,r⟩ := (x.valid h).reads
    exact r.sandwich
  plusPoly := addP
  mulPoly := zP
  indPoly := testP
  plus_caps := Fiber.add_caps
  plus_deg := add_deg
  mul_caps h n := by
    rw [← Fiber.scale_zsmul]
    exact Fiber.scale_caps h n
  mul_deg := z_deg
  ind_eq hn _ hx h y := Fiber.test h y hn hx
  ind_deg := test_deg

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
