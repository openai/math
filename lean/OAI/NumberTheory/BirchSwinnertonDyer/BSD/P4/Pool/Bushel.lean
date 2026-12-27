module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Gesso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Pith

/-!
# Packing filtered splittings and steps
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.CategoryTheory CategoryTheory Log Pack Wide

variable (C : Context)

structure Basket where
  b : C.model.axes → Raw C.R.A
  g : Pool C → Raw C.R.A
  patch (P : Pool C) : Patch P.win (fun n => b (P.root n)) (g P)
  align : Aligned C.R.W.plotA C.R.palette.live win (fun P n => b (P.root n)) g patch
  M (p : Nat.Primes) : Type
  [grp (p) : AddCommGroup (M p)]
  [vec (p : Nat.Primes) : Module ℚ_[p] (M p)]
  flag (p : Nat.Primes) (j : ℕ) : Submodule ℚ_[p] (M p)
  l (x) (p : Nat.Primes) : Columns ℚ_[p] (M p) ((C.bead x).S.finite p) ((b x).finite p)
  t (P) (p : Nat.Primes) : Columns ℚ_[p] (M p) ((Raw.unit C.R.A).finite p) ((g P).finite p)
  jets (P : Pool C) (p : Nat.Primes) : (P.patchS.finite p).HasColumns ((patch P).finite p) (fun n => l (P.root n) p) (t P p)

attribute [instance] Basket.grp Basket.vec

variable {C}

namespace Basket

variable (A B D : Basket C)

abbrev low {x} (f : A.b x ⟶ B.b x) :=
  ∀ p j, (A.l x p).Carries (B.l x p) (A.flag p j) (B.flag p j) (f.finite p)

abbrev high {P} (f : A.g P ⟶ B.g P) :=
  ∀ p j, (A.t P p).Carries (B.t P p) (A.flag p j) (B.flag p j) (f.finite p)

abbrev take (f : ∀ x, A.b x ⟶ B.b x) (P) :=
  (A.patch P).pack (B.patch P) (fun n => f (P.root n))

abbrev has (f : ∀ x, A.b x ⟶ B.b x) (g : ∀ P, A.g P ⟶ B.g P) :=
  ∀ P, (A.patch P).Has (B.patch P) (fun n => f (P.root n)) (g P)

lemma take_ok {f : ∀ x, A.b x ⟶ B.b x} (s : Bead.Shows C f) :
    Shows C (A.take B f) ∧ A.has B f (A.take B f) := by
  have h : TrialGood C.R.W.plotA C.R.palette.live (fun P n => f (P.root n)) :=
    s.reindex (fun t : Pool C × ℕ => t.1.root t.2)
  exact ⟨(armed C).shows A.align B.align h, (armed C).has A.align B.align h⟩

lemma carry {f g} (s : A.has B f g) (ok : ∀ x, A.low B (f x)) :
    ∀ P, A.high B (g P) := by
  intro P p j x hx u hu
  have a := (s P).finite p
  exact ((((A.jets P p).col x).comp a).comp ((B.jets P p).row u)).eq_of_eq
    ((armedFinite C p).sep P) .zero (fun _ => ok _ p j x hx u hu)

lemma step (j)
    (h : ∃ e : ∀ x, A.b x ⟶ A.b x, Bead.Shows C e ∧
      ∀ x p, (A.l x p).Crop (A.flag p j) ((e x).finite p)) :
    ∃ e : ∀ P, A.g P ⟶ A.g P, Shows C e ∧
      ∀ P p, (A.t P p).Crop (A.flag p j) ((e P).finite p) := by
  obtain ⟨f,s,k⟩ := h
  refine ⟨_, (A.take_ok A s).1, fun P p => ?_⟩
  have a := ((A.take_ok A s).2 P).finite p
  have z := (armedFinite C p).sep P
  have c := A.jets P p
  exact ⟨fun v hv => ((c.col v).comp a).eq_of_eq z (c.col v) fun _ => (k _ p).left v hv,
    fun u hu => (a.comp (c.row u)).eq_of_eq z .zero fun _ => (k _ p).lands u hu⟩

lemma splitting
    {i I q Q} (a : A.has B i I) (b : B.has D q Q)
    (h : ∃ d : ∀ x, Splitting (i x) (q x),
      Bead.Shows C (fun x => (d x).r) ∧ Bead.Shows C (fun x => (d x).s) ∧
      (∀ x, B.low A (d x).r) ∧ (∀ x, D.low B (d x).s)) :
    ∃ d : ∀ P, Splitting (I P) (Q P),
      Shows C (fun P => (d P).r) ∧ Shows C (fun P => (d P).s) ∧
      (∀ P, B.high A (d P).r) ∧ (∀ P, D.high B (d P).s) := by
  obtain ⟨d,r,s,m,n⟩ := h
  obtain ⟨r',c⟩ := B.take_ok A r
  obtain ⟨s',l⟩ := D.take_ok B s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P
    have sep := (armed C).sep P
    exact {
      r := B.take A (fun x => (d x).r) P
      s := D.take B (fun x => (d x).s) P
      zero := ((a P).comp (b P)).eq_of_eq sep .zero fun _ => (d _).zero
      i_r := ((a P).comp (c P)).eq_of_eq sep (.id _) fun _ => (d _).i_r
      s_p := ((l P).comp (b P)).eq_of_eq sep (.id _) fun _ => (d _).s_p
      total := (((c P).comp (a P)).add ((b P).comp (l P))).eq_of_eq sep (.id _) fun _ => (d _).total
    }
  · exact r'
  · exact s'
  · exact B.carry A c m
  · exact D.carry B l n

end Basket

variable (C) (U V W : Primary)

def nectar : Basket C where
  b x := (C.bead x).D U
  g P := P.D U
  patch P := P.patchD U
  align := alignD C U
  M := U.dR
  flag := U.flag
  l x p := (C.bead x).jetD U p
  t P := P.jetD U
  jets P := P.has_jetD U

def sour : Basket C where
  b x := (C.bead x).N U
  g P := P.N U
  patch P := P.patchN U
  align := alignN C U
  M p := Module.Dual ℚ_[p] (U.dR p)
  flag p j := (U.flag p j).dualAnnihilator
  l x p := (C.bead x).jetN U p
  t P := P.jetN U
  jets P := P.has_jetN U

public theorem paintAll (j : ℕ) : Painted C U j :=
  (nectar C U).step j (C.horiz.stepD C U j)

public theorem peelAll (j : ℕ) :
    ∃ e : ∀ P : Pool C, P.N U ⟶ P.N U, Shows C e ∧
      ∀ (P : Pool C) p, (P.jetN U p).Crop (U.flag p j).dualAnnihilator ((e P).finite p) :=
  (sour C U).step j (C.horiz.stepN C U j)

variable {C} (P : Pool C)

lemma hasPos (f : Coeff.GeoMap U.obj V.obj) :
    (nectar C U).has (nectar C V)
      (fun x => (C.bead x).dmap U V f) (fun P => P.dmap U V f) :=
  fun P => P.has_dmap U V f

public theorem follows_dmap (P : Pool C) (U V : Primary) (f : Coeff.GeoMap U.obj V.obj) :
    P.Follows (P.dmap U V f) :=
  (nectar C U).carry (nectar C V) (hasPos U V f)
    (fun x => (C.bead x).follows_dmap U V f) P

public abbrev FollowsN (P : Pool C) {U V : Primary} (f : P.N U ⟶ P.N V) :=
  ∀ p j, (P.jetN U p).Carries (P.jetN V p)
    (U.flag p j).dualAnnihilator (V.flag p j).dualAnnihilator (f.finite p)

public def nmap (P : Pool C) (U V : Primary) (f : Coeff.GeoMap U.obj V.obj) :
    P.N V ⟶ P.N U :=
  (sour C V).take (sour C U) (fun x => (C.bead x).nmap U V f) P

lemma hasNeg (f : Coeff.GeoMap U.obj V.obj) :
    (sour C V).has (sour C U)
      (fun x => (C.bead x).nmap U V f) (fun P => P.nmap U V f) :=
  ((sour C V).take_ok (sour C U) (C.horiz.shows_nmap C U V f)).2

public lemma shows_nmap (C : Context) (U V : Primary) (f : Coeff.GeoMap U.obj V.obj) :
    Shows C (fun P => P.nmap U V f) :=
  ((sour C V).take_ok (sour C U) (C.horiz.shows_nmap C U V f)).1

public lemma has_nmap (P : Pool C) (U V : Primary) (f : Coeff.GeoMap U.obj V.obj) :
    (P.patchN V).Has (P.patchN U)
      (fun n => (P.trial n).nmap U V f) (P.nmap U V f) :=
  hasNeg U V f P

public theorem follows_nmap (P : Pool C) (U V : Primary) (f : Coeff.GeoMap U.obj V.obj) :
    P.FollowsN (P.nmap U V f) :=
  (sour C V).carry (sour C U) (hasNeg U V f)
    (fun x => (C.bead x).follows_nmap U V f) P

variable (P : Pool C) (U V W : Primary)

public lemma nmap_comp (f : Coeff.GeoMap U.obj V.obj) (g : Coeff.GeoMap V.obj W.obj) :
    P.nmap U W (g.comp f) = P.nmap V W g ≫ P.nmap U V f :=
  (P.has_nmap U W _).eq_of_eq ((armed C).sep P)
    ((P.has_nmap V W g).comp (P.has_nmap U V f))
    (fun n => (P.trial n).nmap_comp U V W f g)

public lemma nmap_add (f g : Coeff.GeoMap U.obj V.obj) :
    P.nmap U V (f+g) = P.nmap U V f + P.nmap U V g :=
  (P.has_nmap U V _).eq_of_eq ((armed C).sep P)
    ((P.has_nmap U V f).add (P.has_nmap U V g))
    (fun n => (P.trial n).nmap_add U V f g)

public lemma nmap_id :
    P.nmap U U (.id _) = 𝟙 _ :=
  (P.has_nmap U U _).eq_of_eq ((armed C).sep P)
    (.id _) (fun n => (P.trial n).nmap_id U)

variable (C) {U V W} (i : U ⟶ V) (q : V ⟶ W)

public theorem splittingD (seq : Coeff.Designated i.hom q.hom) :
    ∃ d : ∀ P : Pool C, Splitting (P.mapD i) (P.mapD q),
      Shows C (fun P => (d P).r) ∧ Shows C (fun P => (d P).s) ∧
      (∀ P : Pool C, P.Follows (d P).r) ∧ (∀ P : Pool C, P.Follows (d P).s) :=
  (nectar C U).splitting (nectar C V) (nectar C W)
    (hasPos U V _) (hasPos V W _) (C.horiz.splittingD C i q seq)

public theorem splittingN (seq : Coeff.Designated i.hom q.hom) :
    ∃ d : ∀ P : Pool C, Splitting (P.nmap V W q.hom.geo) (P.nmap U V i.hom.geo),
      Shows C (fun P => (d P).r) ∧ Shows C (fun P => (d P).s) ∧
      (∀ P : Pool C, P.FollowsN (d P).r) ∧ (∀ P : Pool C, P.FollowsN (d P).s) :=
  (sour C W).splitting (sour C V) (sour C U)
    (hasNeg V W _) (hasNeg U V _) (C.horiz.splittingN C i q seq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
