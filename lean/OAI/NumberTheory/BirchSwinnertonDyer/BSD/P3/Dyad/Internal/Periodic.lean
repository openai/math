module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Disc

/-!
# Cycle formula

Periodic complexes of germ spaces; trace (absolute torsion) for
subexponential-size terms. Use actual volumes in the cycle sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

/-- Parity, with flip involutive by reduction. -/
structure Idx where
  i : ZMod 2
  j : ZMod 2
  next : i + 1 = j

namespace Idx

abbrev bar (k : Idx) : Idx := ⟨k.j,k.i,by
  rw [← k.next,add_assoc,show (1 : ZMod 2) + 1 = 0 by decide,add_zero]⟩

instance : Zero Idx := ⟨⟨0,1,rfl⟩⟩
instance : One Idx := ⟨⟨1,0,rfl⟩⟩

@[simp] theorem bar_bar (k : Idx) : k.bar.bar = k := rfl
@[simp] theorem bar_zero : bar 0 = 1 := rfl
@[simp] theorem bar_one : bar 1 = 0 := rfl

theorem cases (k : Idx) : k = 0 ∨ k = 1 := by
  obtain ⟨i,_,rfl⟩ := k
  rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
  · left; rfl
  · right; rfl

end Idx

def alt {M : Type*} [AddCommGroup M] (v : Idx → M) := v 0 - v 1

theorem alt_add {M : Type*} [AddCommGroup M] (u v : Idx → M) :
    alt (fun k => u k + v k) = alt u + alt v := by dsimp [alt]; abel

theorem alt_bar {M : Type*} [AddCommGroup M] (u : Idx → M) :
    alt (fun k => u k.bar) = -alt u := (neg_sub ..).symm

variable {X Y Z : Idx → Obj G P}

abbrev Odd (X : Idx → Obj G P) := ∀ k, Elt (X k) ⟶ Elt (X k.bar)
abbrev Even (X Y : Idx → Obj G P) := ∀ k, Elt (X k) ⟶ Elt (Y k)

def Square (d : Odd X) : Prop := ∀ k, d k ≫ d k.bar = 0

def Clean (d : Odd X) : Prop := ∀ k, Runs (d k) (d k.bar)

def Chain (d : Odd X) (e : Odd Y) (i : Even X Y) : Prop :=
  ∀ k, i k ≫ e k = d k ≫ i k.bar

variable {d : Odd X} {e : Odd Y} {r : Odd Z} {i : Even X Y}

theorem Square.app (h : Square d) (k ξ) : d k.bar (d k ξ) = 0 :=
  app_congr (h k) ξ

theorem Clean.square (h : Clean d) : Square d := fun k => (h k).zero

theorem Chain.app (h : Chain d e i) (k ξ) :
    e k (i k ξ) = i k.bar (d k ξ) :=
  app_congr (h k) ξ

theorem Chain.comp (h : Chain d e i) {j : Even Y Z} (g : Chain e r j) :
    Chain d r (fun k => i k ≫ j k) := by
  intro k; rw [Category.assoc,g,← Category.assoc,h,Category.assoc]

theorem Chain.inv (h : Chain d e i) [∀ k, IsIso (i k)] :
    Chain e d (fun k => inv (i k)) := by
  intro k
  rw [IsIso.inv_comp_eq,← Category.assoc,h]
  simp

theorem Square.pull (he : Square e) (hi : Chain d e i) (m : ∀ k, Reflects (i k)) :
    Square d := by
  intro k; ext ξ
  simp only [comp_app,zero_app]
  apply (m k.bar.bar).inj
  rw [← hi.app,← hi.app,he.app,map_zero]

theorem Clean.iso (hd : Clean d) (hi : Chain d e i) [∀ k, IsIso (i k)] :
    Clean e := by
  refine fun k => ⟨hd.square.pull hi.inv (fun _ => reflects_iso _) k, ?_⟩
  intro a η l z
  obtain ⟨ξ,l',h⟩ := (hd k).fill (l.map (inv (i k.bar))) (by rw [hi.inv.app,z,map_zero])
  exact ⟨_,l'.map (i k),by rw [hi.app,h,inv_self_app]⟩

def SubexpTerms (X : Idx → Obj G P) : Prop := ∀ k, SubexpRank (X k)

abbrev Cycle (d : Odd X) (k) := Kernel (d k)
abbrev incCycle (d : Odd X) (k) := toTerm (d k)

def project (d : Odd X) (k) : Elt (X k) ⟶ Cycle d k.bar :=
  Classical.epsilon fun q => q ≫ incCycle d k.bar = d k

def trace (d : Odd X) := alt fun k => defect (incCycle d k) (project d k)

namespace Clean

theorem factor (hd : Clean d) (k) : project d k ≫ incCycle d k.bar = d k :=
  Classical.epsilon_spec (p := fun q => q ≫ incCycle d k.bar = d k)
    ((reflects_toTerm _).lift _ fun _ =>
      (runs_toTerm _).range (hd.square.app ..))

theorem seq (hd : Clean d) (k) : SeqOK (incCycle d k) (project d k) where
  zero := by
    have := (reflects_toTerm (d k.bar)).mono
    rw [← cancel_mono (incCycle d k.bar),Category.assoc,hd.factor,(runs_toTerm _).zero]
    simp
  fill := fun _ _ l e => (runs_toTerm (d k)).fill l
    (by rw [← hd.factor,comp_app,e,map_zero])
  left := reflects_toTerm _
  right := by
    intro _ c l
    obtain ⟨_,lx,e⟩ := (hd k).fill (l.map (incCycle d k.bar)) ((runs_toTerm _).app c)
    exact ⟨_,lx,(reflects_toTerm _).inj ((app_congr (hd.factor k) _).trans e)⟩

theorem finite [P.Saturated] (hd : Clean d) (hX : SubexpTerms X) (k) :
    FiniteSpace (Cycle d k) :=
  finiteSpace_of_both (hX k).finiteSpace (hX k.bar).finiteSpace
    (hd.seq k).left (hd.seq k.bar).right

theorem moderate [P.Saturated] (hd : Clean d) (hX : SubexpTerms X) :
    Moderate (trace d) :=
  let g k := moderate_defect (hd.seq k) (hd.finite hX k) (hX k).finiteSpace (hd.finite hX _)
  (g 0).sub (g 1)

end Clean

abbrev reverse (X : Idx → Obj G P) (k : Idx) := X k.bar
abbrev back (d : Odd X) : Odd (reverse X) := fun k => d k.bar

theorem Clean.back (hd : Clean d) : Clean (back d) := fun k => hd k.bar

theorem trace_back (d : Odd X) : trace (back d) = - trace d :=
  alt_bar (fun k => defect (incCycle d k) (project d k))

/-! ## Isomorphisms -/

section
variable {M : Idx → Space G P}
  {j : ∀ k, M k ⟶ Elt (Y k)}
  {q : ∀ k, Elt (Y k) ⟶ M k.bar}
  (s : ∀ k, SeqOK (j k) (q k)) (h : ∀ k, q k ≫ j k.bar = e k)

include s h

private theorem lift_cycle (hd : Clean d) (hi : Chain d e i) :
    ∃ f : ∀ k, Cycle d k ⟶ M k,
      (∀ k, incCycle d k ≫ i k = f k ≫ j k) ∧
      ∀ k, project d k ≫ f k.bar = i k ≫ q k := by
  choose f hf using fun k => (s k).left.lift (incCycle d k ≫ i k) (fun x => by
    apply (s k).range
    apply (s k.bar).left.inj
    rw [← comp_app (q k),h,comp_app,hi.app,(runs_toTerm _).app,map_zero,map_zero])
  refine ⟨f,fun _ => (hf _).symm,fun k => ?_⟩
  have := (s k.bar).left.mono
  rw [← cancel_mono (j k.bar), Category.assoc,hf, ← Category.assoc,hd.factor,
    Category.assoc,h,hi]

private theorem trace_change [P.Saturated] (hX : SubexpTerms X)
    (hd : Clean d) (hi : Chain d e i) [∀ k, IsIso (i k)] :
    (alt fun k => defect (j k) (q k)) = trace d + alt (fun k => glog (i k)) := by
  obtain ⟨f,u,v⟩ := lift_cycle s h hd hi
  have z (k x) : j k (f k x) = i k (incCycle d k x) := app_congr (u k).symm x
  have iso (k) : IsIso (f k) := by
    have a : Reflects (f k) := fun _ _ l =>
      (hd.seq k).left (reflects_iso (i k) (by rw [← z]; exact l.map _))
    refine a.iso fun y => ?_
    obtain ⟨x,hx⟩ := ((covers_iso (i k.bar)).comp (s k.bar).right).surj y
    exact ⟨_,(app_congr (v k.bar) x).trans hx⟩
  have n (k) := defect_naturality (hd.seq k) (s k) (hd.finite hX k)
    (hX k).finiteSpace (hd.finite hX _) (f k) (i k) (f k.bar) (u k) (v k)
  dsimp only [trace,alt]
  rw [sub_eq_iff_eq_add.mp (n 0),sub_eq_iff_eq_add.mp (n 1), show glog (f (Idx.bar 0)) = glog (f 1) from rfl,
    show glog (f (Idx.bar 1)) = glog (f 0) from rfl]
  abel

theorem trace_rule [P.Saturated] (hY : SubexpTerms Y) (he : Clean e) :
    trace e = alt fun k => defect (j k) (q k) := by
  rw [trace_change s h hY he (i := fun _ => 𝟙 _) (by intro; simp)]
  simp [alt]

end

theorem trace_iso [P.Saturated] (hX : SubexpTerms X)
    (hd : Clean d) (hi : Chain d e i) [∀ k, IsIso (i k)] :
    trace e = trace d + alt (fun k => glog (i k)) :=
  trace_change (hd.iso hi).seq (hd.iso hi).factor hX hd hi

variable {p : Even Y Z}

theorem clean_quotient (s : ∀ k, SeqOK (i k) (p k))
    (hd : Clean d) (he : Clean e)
    (hi : Chain d e i) (hp : Chain e r p) :
    Clean r := by
  intro k
  constructor
  · ext z
    obtain ⟨_,rfl⟩ := (s k).right.surj z
    rw [comp_app,hp.app,hp.app,he.square.app,map_zero,zero_app]
  · intro _ z l w
    obtain ⟨y,ly,rfl⟩ := (s k.bar).right l
    rw [hp.app] at w
    obtain ⟨x,lx,hx⟩ := (s k).fill (ly.map _) w
    have h : d k x = 0 := (s k.bar).left.inj (by
      rw [← hi.app,hx,he.square.app k.bar,map_zero])
    obtain ⟨u,lu,rfl⟩ := (hd k.bar).fill lx h
    obtain ⟨_,lv,hv⟩ := (he k).fill (ly.sub (lu.map (i k.bar))) (by
      rw [map_sub,hi.app,hx,sub_self])
    exact ⟨_,lv.map (p k),by rw [hp.app,hv,map_sub,(s _).app,sub_zero]⟩

theorem trace_seq [P.Saturated]
    (hX : SubexpTerms X) (hY : SubexpTerms Y) (hZ : SubexpTerms Z)
    (s : ∀ k, SeqOK (i k) (p k))
    (hd : Clean d) (he : Clean e)
    (hi : Chain d e i) (hp : Chain e r p) :
    trace e = trace d + trace r + alt (fun k => defect (i k) (p k)) := by
  have hr := clean_quotient s hd he hi hp
  obtain ⟨f,a,b⟩ := lift_cycle he.seq he.factor hd hi
  obtain ⟨g,c,m⟩ := lift_cycle hr.seq hr.factor he hp
  have u (k x) : incCycle e k (f k x) = i k (incCycle d k x) := app_congr (a k).symm x
  have v (k x) : incCycle r k (g k x) = p k (incCycle e k x) := app_congr (c k).symm x
  have t (k) : SeqOK (f k) (g k) := {
    left := fun _ _ l => (hd.seq k).left ((s k).left (by rw [← u]; exact l.map _))
    right := fun _ _ l =>
      let ⟨_,lx,hx⟩ := ((s k.bar).right.comp (hr.seq k.bar).right) l
      ⟨_,lx.map (project e k.bar),(app_congr (m k.bar) _).trans hx⟩
    zero := by
      ext
      exact (hr.seq k).left.inj (by rw [comp_app,v,u,(s k).app,zero_app,map_zero])
    fill := by
      intro _ y l hy
      obtain ⟨x,lx,hx⟩ := (s k).fill (l.map (incCycle e k)) (by rw [← v,hy,map_zero])
      have h : d k x = 0 := (s k.bar).left.inj (by
        rw [← hi.app,hx,(runs_toTerm _).app,map_zero])
      obtain ⟨_,lc,rfl⟩ := (runs_toTerm _).fill lx h
      exact ⟨_,lc,(he.seq k).left.inj ((u ..).trans hx)⟩
  }
  have n (k) := defect_interchange
    (hY k).finiteSpace (he.finite hY k) (hX k).finiteSpace
    (hd.finite hX k) (hd.finite hX k.bar) (he.finite hY k.bar)
    (hr.finite hZ k) (hZ k).finiteSpace (hr.finite hZ k.bar)
    (hd.seq k) (he.seq k) (hr.seq k) (t k) (s k) (t k.bar)
    (a k) (b k).symm (c k) (m k).symm
  have y := congrArg alt (funext n)
  rw [alt_add,alt_add,alt_add,alt_add,alt_bar (fun k => defect (f k) (g k)),
    add_neg_cancel_right] at y
  change trace e = _ + trace d + trace r at y
  rw [y]; abel

/-! ## Special evaluation with disc stretches -/

def W (d : Odd X) (a b : ℝ) (k) :=
  disc (X k) a + push (d k.bar) (disc (X k.bar) b)

private def projected (d : Odd X) (a : ℝ) (k) :=
  push (project d k) (disc (X k) a)

variable [P.Saturated] {a b c : ℝ}

private theorem vol_W (hX : SubexpTerms X) (hd : Clean d)
    (h : a < b - 1) (k) :
    vol (W d a b k) = defect (incCycle d k) (project d k) +
      (vol (projected d a k) + vol (projected d b k.bar)) := by
  have v := (hd.seq k).stretch
    ((disc_buffer (X k.bar) b).push (hd.seq k.bar).right)
    (disc_buffer _ a).belt (disc_fits _ h)
  erw [push_comp,hd.factor k.bar] at v
  exact (eq_sub_iff_add_eq.mp (defect_eq (hd.seq k)
    (hd.finite hX k) (hX k).finiteSpace (hd.finite hX k.bar) v)).symm

def V (d : Odd X) (a b : ℝ) := alt fun k => vol (W d a b k)

theorem trace_eq (hX : SubexpTerms X) (hd : Clean d)
    (h : a < b - 1) (t : b < c - 1) :
    trace d = V d a b + V d b c - V d a c := by
  let f (x) := alt fun k => vol (projected d x k)
  have w {x y} (xy : x < y - 1) : V d x y = trace d + (f x + -f y) := by
    rw [V,funext (vol_W hX hd xy),alt_add,alt_add,
      alt_bar (fun k => vol (projected d y k))]
    rfl
  rw [w h,w t,w (by linarith)]; abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
