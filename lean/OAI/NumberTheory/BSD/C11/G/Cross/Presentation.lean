module
public import OAI.NumberTheory.BSD.C11.G.Cross.Bundle
import OAI.NumberTheory.BSD.AG.VB.Prod

/-!
# Relative presentations of middle bundles

Pass the grid presentations and two-grid comparison to bundles.
A recurring trick is to compile tables of section values on the
k fibers into bundle maps to finite sample spaces, so equality of
their values at a fiber is equivalent to equality of tables there.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

variable {Y : Shape} {p q : Vec} {m n : ℕ}
variable {r : Rail Y p m} {s : Rail Y q n} {L : Line (Y ×ₛ surf).sp} {A : Mat}
variable {E F W W' : VB Y.sp} {u : Y.K → Fib E → Table m}

namespace Rail

/-- A family of tables that are grid pieces and depend by covectors. -/
structure Writes (r : Rail Y p m) (L : Line (Y ×ₛ surf).sp) (E : VB Y.sp)
    (u : Y.K → Fib E → Table m) : Prop where
  mem (y v) : u y v ∈ (r.grid y).pieces (fiber L y)
  covar (i x) : Covar E (r.target L i x) (fun y v => u y v i x)

/-- Restrict families of sections to tables. -/
def trace (r : Rail Y p m) (L : Line (Y ×ₛ surf).sp) (y : Y.K)
    (v : Fib (sec L)) : Table m :=
  (r.grid y).along (secRow' L y v)

lemma Valid.trace (hr : r.Valid) (h : IsSec L) :
    Writes r L (sec L) (r.trace L) := by
  refine ⟨fun y v => Grid.along_mem _ (h.mem' y v), fun i x => ?_⟩
  refine ⟨secAlong L Map.id (r.atU i x), fun y v => ?_⟩
  refine (fib_secAlong Map.id (r.atU i x) y v ()).trans ?_
  rw [Map.id_apply, hr.at_eq]
  rfl

lemma Writes.cut [Basic] (h : r.Writes L E u) (hr : r.Valid) :
    r.Writes (L + r.cut) E u := by
  constructor
  · intro y v
    rw [fiber_add, hr.cut_eq, Grid.pieces_cut]
    exact h.mem y v
  · intro i x
    rw [target_add, hr.trivial, add_zero]
    exact h.covar i x

lemma Writes.cross [Curve.CoordAPI] [Curve.ThetaAPI] (h : r.Writes L E u)
    (hr : r.Valid) (hs : s.Valid) :
    r.Writes (L + s.cut) E
      (fun y v => u y v * (r.grid y).along (s.grid y).z) := by
  constructor
  · intro y v
    rw [fiber_add, hs.cut_eq]
    exact Grid.pieces_mul (h.mem y v) (Grid.along_mem _ (Grid.z_mem _))
  · intro i x
    rw [target_add]
    refine ((h.covar i x).mul (Γ'.pull hs.z_mem (r.flag i x))).congr (fun y v => ?_)
    rw [hr.flag]
    rfl

/-- Compare two table families in a common sample bundle. -/
lemma Writes.record [Absolute] [Tors.PtAPI] {u' : Y.K → Fib F → Table m}
    (he : r.Writes L E u) (hf : r.Writes L F u')
    (h : ∀ y, Form' (fiber L y) A) :
    ∃ (T : VB Y.sp) (e : E ⟶ᵥ T) (f : F ⟶ᵥ T),
      (∀ y v w, fib e y v = fib f y w ↔ u y v = u' y w) ∧
      (∀ y v w, fib e y v = -fib f y w ↔ u y v = -u' y w) := by
  classical
  obtain ⟨C,hc⟩ : ∃ C : Finset Tors, form A p < C.card := by
    obtain ⟨C,hc⟩ := Infinite.exists_subset_card_eq Tors ((form A p).toNat + 1)
    exact ⟨C, by omega⟩
  let S : Fin m → Finset Tors := fun _ => C
  let D : Sample S → Line Y.sp := fun z => r.target L z.1 z.2.val.pt
  obtain ⟨e,hem⟩ := package D (fun y v => sample S (u y v)) (fun _ => he.covar ..)
  obtain ⟨f,hfm⟩ := package D (fun y w => sample S (u' y w)) (fun _ => hf.covar ..)
  refine ⟨Tuple D,e,f,fun y v w => ?_,fun y v w => ?_⟩
  · rw [← (coords D).injective.eq_iff, hem, hfm]
    exact ⟨Grid.pieces_eq (h y) (fun _ => hc) (he.mem y v) (hf.mem y w), congrArg _⟩
  · rw [← (coords D).injective.eq_iff, map_neg, hem, hfm, ← map_neg]
    exact ⟨Grid.pieces_eq (h y) (fun _ => hc) (he.mem y v)
      (Submodule.neg_mem _ (hf.mem y w)), congrArg _⟩

lemma trace_zero (r : Rail Y p m) (L : Line (Y ×ₛ surf).sp) (y) :
    r.trace L y 0 = 0 := by
  rw [trace, map_zero, map_zero]

lemma Valid.form [Absolute] (hr : r.Valid)
    (h : ∀ y, Form' (fiber L y) A) (y) :
    Form' (fiber (L + r.cut) y) (A + toll p m) := by
  rw [fiber_add, hr.cut_eq]
  exact Absolute.step (h y) _

lemma trace_range (hr : r.Valid) (hs : IsSec (L + r.cut)) (y) (a) :
    (∃ v, r.trace (L + r.cut) y v = a) ↔ a ∈ (r.grid y).exts (fiber L y) := by
  rw [Grid.mem_exts, ← hr.cut_eq, ← fiber_add, ← hs.range' y]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_, ⟨v,rfl⟩, rfl⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,rfl⟩

end Rail

lemma Pieces.writes (h : Pieces r L E u) : r.Writes L E u := ⟨h.mem,h.covar⟩

variable [Basic] [Absolute] [Relative] [Curve.CoordAPI] [Tors.PtAPI] [AuxGeom.Good Y]

/-- Build the middle from any pieces in a positive direction.
Restriction is a bundle map by factoring through sample bundles. -/
lemma Pieces.build (hp : Pieces r L E u) (hr : r.Valid)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m) :
    ∃ (W : VB Y.sp) (f : E ⟶ᵥ W), Pres r L f u := by
  have hs := Relative.surf_sec (hr.form h) ha.pd
  obtain ⟨T,e,f,w,-⟩ := (hr.trace hs).record (hp.writes.cut hr) (hr.form h)
  have hi : f.Inj := by
    refine inj_of_zero f (fun y v hv => hp.inj y ?_)
    rw [hp.zero, eq_comm, ← Rail.trace_zero r (L + r.cut) y, ← w, map_zero, hv]
  obtain ⟨j,hj⟩ := Relative.lift hi e (by
    intro y v
    have hm := (Rail.trace_range hr hs y _).mp ⟨v,rfl⟩
    obtain ⟨v',hv'⟩ := hp.onto y (Grid.exts_le _ _ hm)
    exact ⟨v', ((w y v v').mpr hv'.symm).symm⟩)
  have hw (y v v') : fib j y v = v' ↔ r.trace (L + r.cut) y v = u y v' := by
    rw [← (fib_inj hi y).eq_iff, fib_square hj, w]
  have hji : j.Inj := by
    refine inj_of_zero j (fun y v hv => hs.inj' y ?_)
    rw [hw, hp.zero] at hv
    have hm := hs.mem' y v
    rw [map_zero]
    -- avoid rewriting the bundle parameter
    refine (hr.good y).pos_inj (h y) ha _ ?_ hv
    rw [← hr.cut_eq, ← fiber_add]
    exact hm
  obtain ⟨W,g,hg⟩ := Relative.coker hji
  refine ⟨W, g, hp, hg.surj, fun y v => ?_⟩
  rw [fib_zero_iff hg, ← Rail.trace_range hr hs]
  exact exists_congr (fun _ => hw ..)

end OAI.NumberTheory.BSD.C11.G.Cross
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

variable {Y : Shape}

private lemma pair_target [Relative] [AuxGeom.Good Y] {T T' E F S : VB Y.sp}
    (a : S ⟶ᵥ T) (b : S ⟶ᵥ T') (e : E ⟶ᵥ T) (f : F ⟶ᵥ T')
    (h : ∀ y v, fib a y v = 0 → fib b y v = 0 → v = 0) :
    ∃ (Q : VB Y.sp) (m : E ⟶ᵥ Q) (n : F ⟶ᵥ Q),
      ∀ y v w, fib m y v = fib n y w ↔
        ∃ s, fib a y s = fib e y v ∧ fib b y s = -fib f y w := by
  let unzip : Fib (T.prod T') ≃ₗ[k] Fib T × Fib T' :=
    LinearEquiv.sumArrowLequivProdArrow T.ι T'.ι k k
  have un {V : VB Y.sp} (l : V ⟶ᵥ T) (r : V ⟶ᵥ T') (y v) :
      unzip (fib (l.prod r) y v) = (fib l y v, fib r y v) := by
    exact (VB.prodFiber T T' (Y.point y)).apply_symm_apply (fib l y v, fib r y v)
  have hi : (a.prod b).Inj := by
    refine inj_of_zero _ (fun y v hv => ?_)
    have hh := congrArg unzip hv
    rw [un, map_zero] at hh
    exact h y v (congrArg Prod.fst hh) (congrArg Prod.snd hh)
  obtain ⟨Q,g,hg⟩ := Relative.coker hi
  refine ⟨Q,g.comp (e.prod 0), g.comp (VB.Hom.prod 0 f), fun y v w => ?_⟩
  rw [fib_comp_apply, fib_comp_apply, ← sub_eq_zero, ← map_sub, fib_zero_iff hg]
  refine exists_congr (fun s => ?_)
  rw [← unzip.injective.eq_iff, map_sub, un, un, un,
    fib_zero, fib_zero, LinearMap.zero_apply, LinearMap.zero_apply,
    Prod.mk_sub_mk, sub_zero, zero_sub, Prod.mk.injEq]

variable {p q : Vec} {m n : ℕ}
variable {r : Rail Y p m} {s : Rail Y q n} {L : Line (Y ×ₛ surf).sp} {A : Mat}
variable {E F W W' : VB Y.sp} {u : Y.K → Fib E → Table m} {u' : Y.K → Fib F → Table n}
variable [Basic] [Absolute] [Relative] [Curve.CoordAPI] [Tors.PtAPI] [AuxGeom.Good Y]
variable [MulFib] [Curve.ThetaAPI]

/-- Relative joint restriction quotient. Compare local pieces via it. -/
lemma Pieces.target (he : Pieces r L E u) (hf : Pieces s L F u')
    (hr : r.Valid) (hs : s.Valid) (hx : area p q ≠ 0)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m) :
    ∃ (Q : VB Y.sp) (l : E ⟶ᵥ Q) (l' : F ⟶ᵥ Q),
      ∀ y v w, fib l y v = fib l' y w ↔
        (r.grid y).Match (s.grid y) (fiber L y) (u y v) (u' y w) := by
  have hd := hs.form (hr.form h)
  have hg := Relative.surf_sec hd (toll_PD ha.pd ..)
  have ee := (he.writes.cut hr).cross hr hs
  have ff := (hf.writes.cut hs).cross hs hr
  rw [add_right_comm] at ff
  obtain ⟨T,a,e,le,-⟩ := (hr.trace hg).record ee hd
  obtain ⟨T',b,f,_,ri⟩ := (hs.trace hg).record ff hd
  obtain ⟨Q,l,l',w⟩ := pair_target a b e f (by
    intro y v h₁ h₂
    have hz := (le y v 0).mp (by rw [h₁, map_zero])
    have hz' := (ri y v 0).mp (by rw [h₂, map_zero, neg_zero])
    rw [he.zero, zero_mul] at hz
    rw [hf.zero, zero_mul, neg_zero] at hz'
    apply hg.inj' y
    rw [map_zero]
    refine (hr.good y).joint_inj (hs.good y) hx (h y) ha ?_ hz hz'
    rw [← hr.cut_eq, ← hs.cut_eq, ← fiber_add, ← fiber_add]
    exact hg.mem' y v)
  refine ⟨Q,l,l',fun y v v' => ?_⟩
  rw [w, Grid.Match, ← hr.cut_eq, ← hs.cut_eq, ← fiber_add, ← fiber_add, ← hg.range' y]
  constructor
  · rintro ⟨s,hl,hr⟩
    exact ⟨_, ⟨s,rfl⟩, (le y s v).mp hl, (ri y s v').mp hr⟩
  · rintro ⟨_,⟨s,rfl⟩,hl,hr⟩
    exact ⟨s, (le y s v).mpr hl, (ri y s v').mpr hr⟩

lemma Pres.compare {a : E ⟶ᵥ W} {b : F ⟶ᵥ W'}
    (he : Pres r L a u) (hf : Pres s L b u')
    (hr : r.Valid) (hs : s.Valid) (hx : area p q ≠ 0)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m) (hb : Rise A q n) :
    ∃ e : W ≃ᵥ W', ∀ y v w, fib e.hom y (fib a y v) = fib b y w ↔
      (r.grid y).Match (s.grid y) (fiber L y) (u y v) (u' y w) := by
  obtain ⟨Q,l,l',hw⟩ := he.target hf.toPieces hr hs hx h ha
  have hw' (y v w) : fib l y v = fib l' y w ↔
      (s.grid y).Match (r.grid y) (fiber L y) (u' y w) (u y v) :=
    (hw y v w).trans ⟨Grid.Match.swap,Grid.Match.swap⟩
  obtain ⟨e,he'⟩ := Cross.compare he.surj hf.surj l l'
    (fun y v => by
      have := hw y v 0
      rwa [map_zero, hf.zero, (hs.good y).match_zero hx (he.mem y v), ← he.ker] at this)
    (fun y w => by
      have := hw' y 0 w
      rwa [map_zero, eq_comm, he.zero,
        (hr.good y).match_zero (swap_ne hx) (hf.mem y w), ← hf.ker] at this)
    (fun y v => by
      obtain ⟨_,hg,hm⟩ := (hr.good y).exists_match (H := s.grid y) hx (h y) hb (he.mem y v)
      obtain ⟨w,rfl⟩ := hf.onto y hg
      exact ⟨w, (hw y v w).mpr hm⟩)
    (fun y w => by
      obtain ⟨_,hg,hm⟩ := (hs.good y).exists_match
        (H := r.grid y) (swap_ne hx) (h y) ha (hf.mem y w)
      obtain ⟨v,rfl⟩ := he.onto y hg
      exact ⟨v, (hw' y v w).mpr hm⟩)
  exact ⟨e, fun y v w => (he' y v w).trans (hw y v w)⟩

lemma Middle.compare (he : Middle r L W) (hf : Middle s L W')
    (hr : r.Valid) (hs : s.Valid) (hx : area p q ≠ 0)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m) (hb : Rise A q n) :
    Nonempty (W ≃ᵥ W') := by
  obtain ⟨_,_,_,hp⟩ := he
  obtain ⟨_,_,_,hq⟩ := hf
  obtain ⟨e,-⟩ := hp.compare hq hr hs hx h ha hb
  exact ⟨e⟩

lemma Middle.present (hf : Middle s L W) (he : Pieces r L E u)
    (hr : r.Valid) (hs : s.Valid) (hx : area p q ≠ 0)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m) (hb : Rise A q n) :
    ∃ a : E ⟶ᵥ W, Pres r L a u := by
  obtain ⟨_,_,hp⟩ := he.build hr h ha
  obtain ⟨e⟩ := hp.middle.compare hf hr hs hx h ha hb
  exact ⟨_, hp.trans e⟩

lemma Pres.align {a : E ⟶ᵥ W} (he : Pres r L a u) (hf : Pieces s L F u')
    (hr : r.Valid) (hs : s.Valid) (hx : area p q ≠ 0)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m) (hb : Rise A q n) :
    ∃ b : F ⟶ᵥ W, Pres s L b u' ∧
      ∀ y v w, fib a y v = fib b y w ↔
        (r.grid y).Match (s.grid y) (fiber L y) (u y v) (u' y w) := by
  obtain ⟨_,_,hp⟩ := hf.build hs h hb
  obtain ⟨e,w⟩ := hp.compare he hs hr (swap_ne hx) h hb ha
  refine ⟨_, hp.trans e, fun y v w' => ?_⟩
  rw [eq_comm, fib_comp_apply, w]
  exact ⟨Grid.Match.swap,Grid.Match.swap⟩

end OAI.NumberTheory.BSD.C11.G.Cross

/-! ## Stationary grid -/
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

variable {Y : Shape} {p : Vec} {m : ℕ}

abbrev RowVB (H : Fin m → Line (Y ×ₛ M).sp) := VB.pi (fun i => sec (H i))

def row (H : Fin m → Line (Y ×ₛ M).sp) (y : Y.K) (v : Fib (RowVB H)) : Table m :=
  fun i => secRow' (H i) y (fib (VB.proj (fun j => sec (H j)) i) y v)

namespace Grid

def restrict (G : Grid p m) (L : Line (Y ×ₛ surf).sp) (i : Fin m) : Line (Y ×ₛ M).sp :=
  L.pull (Map.id.prod (G.path i)).hom

private lemma prod_pair {X Y Z W V : Shape} (f : Map X Z) (g : Map Y W)
    (a : Map V X) (b : Map V Y) :
    (f.prod g).comp (a.pair b) = (f.comp a).pair (g.comp b) := rfl

lemma fiber_restrict (G : Grid p m) (L : Line (Y ×ₛ surf).sp) (i y) :
    fiber (G.restrict L i) y = (fiber L y).pull (G.path i).hom := by
  simp only [fiber, restrict, ← Line.pull_comp, ← Map.comp_hom,
    prod_pair, Map.pair_comp, Map.const_comp, Map.id_comp, Map.comp_id]

lemma target_restrict (G : Grid p m) (L : Line (Y ×ₛ surf).sp) (i x) :
    (G.rail Y).target L i x = atPt' (G.restrict L i) x := by
  rw [atPt', restrict, ← Line.pull_comp, ← Map.comp_hom, prod_pair, Map.id_comp,
    Map.comp_const]
  rfl

variable [Absolute] [Relative] [AuxGeom.Good Y] {L : Line (Y ×ₛ surf).sp} {A : Mat}

lemma sec_pieces (G : Grid p m) (h : ∀ y, Form' (fiber L y) A) (hp : 0 < form A p)
    (H : Fin m → Line (Y ×ₛ M).sp) (he : ∀ i, H i = G.restrict L i) :
    Pieces (G.rail Y) L (RowVB H) (row H) := by
  have hf (y i) : fiber (H i) y = (fiber L y).pull (G.path i).hom :=
    by rw [he, fiber_restrict]
  have hs (i) : IsSec (H i) := Relative.curve (fun y => by
    rw [hf]; exact Absolute.degree (h y) (G.t i) p) hp
  constructor
  · intro y v i
    change _ ∈ Γ' ((fiber L y).pull (G.path i).hom)
    rw [← hf]
    exact (hs i).mem' y _
  · intro y a ha
    have ex (i) : ∃ v, secRow' (H i) y v = a i := by
      change a i ∈ LinearMap.range _
      rw [(hs i).range', hf]
      exact ha i
    choose v hv using ex
    exact ⟨fun z => v z.1 z.2, funext hv⟩
  · intro y v w e
    funext z
    exact congrFun ((hs z.1).inj' y (congrFun e z.1)) z.2
  · intro i x
    rw [target_restrict, ← he]
    refine ⟨(secGet' (H i) x).comp (VB.proj (fun j => sec (H j)) i), fun y v => ?_⟩
    rw [fib_comp_apply, fib_secGet']
    rfl

lemma Good.exists_middle [Basic] [Curve.CoordAPI] [Curve.ThetaAPI] [Tors.PtAPI]
    {G : Grid p m} (hg : G.Good)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m) :
    ∃ W, Middle (G.rail Y) L W := by
  obtain ⟨W,_,hp⟩ := (G.sec_pieces h ha.pos _ (fun _ => rfl)).build (hg.valid Y) h ha
  exact ⟨W,hp.middle⟩

end Grid
end OAI.NumberTheory.BSD.C11.G.Cross

/-! ## Moving grid: constant pieces and splitting -/
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

private lemma linear_quotient {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    {S T : Submodule R V} (hd : FiniteDimensional R S) :
    ∃ (m n : ℕ) (u : (Fin m → R) ≃ₗ[R] S)
      (q : (Fin m → R) →ₗ[R] (Fin n → R)), Function.Surjective q ∧
      ∀ v, q v = 0 ↔ (u v).val ∈ T := by
  let K := T.comap S.subtype
  let u := (Module.finBasis R S).equivFun.symm
  let e := (Module.finBasis R (S ⧸ K)).equivFun
  refine ⟨_, _, u, e.toLinearMap.comp (K.mkQ.comp u.toLinearMap),
    e.surjective.comp (K.mkQ_surjective.comp u.surjective), fun v => ?_⟩
  change e (K.mkQ (u v)) = 0 ↔ u v ∈ K
  rw [map_eq_zero_iff _ e.injective, ← LinearMap.mem_ker, Submodule.ker_mkQ]

variable {Y : Shape} {p q : Vec} {m n : ℕ} [Relative] [AuxGeom.Good Y]

private lemma constant {r : Rail Y p m} {L : Line (Y ×ₛ surf).sp} (D : Line Y.sp)
    (ht : ∀ i x, r.target L i x = D)
    {S T : Submodule k (Table m)} (hd : FiniteDimensional k S)
    (hs : ∀ y, (r.grid y).pieces (fiber L y) = S)
    (he : ∀ y, (r.grid y).exts (fiber L y) = T) :
    ∃ n : ℕ, Middle r L (Repeat D (Fin n)) := by
  obtain ⟨d,n,u,q,hq,hk⟩ := linear_quotient (T := T) hd
  obtain ⟨f,hf⟩ := repeat_map D q
  let e := coords (fun _ : Fin d => D)
  refine ⟨n, Repeat D (Fin d), f, fun _ v => (u (e v)).val, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y v
    rw [hs]
    exact (u (e v)).property
  · intro y a
    rw [hs]
    intro ha
    obtain ⟨v,hv⟩ := (u.surjective.comp e.surjective) ⟨a,ha⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  · exact fun _ => Subtype.val_injective.comp (u.injective.comp e.injective)
  · intro i x
    rw [ht]
    let ev : Table m →ₗ[k] k := {
      toFun := fun a => a i x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    exact repeat_covar D ((ev.domRestrict S).comp u.toLinearMap)
  · refine Relative.surj (fun y w => ?_)
    obtain ⟨v,hv⟩ := (hq.comp e.surjective) (coords _ w)
    exact ⟨v,(coords _).injective ((hf y v).trans hv)⟩
  · intro y v
    rw [← (coords _).injective.eq_iff, map_zero, hf, hk, he]

variable [Absolute] [Basic] {A : Mat} {B : Line surf.sp}

lemma Grid.move_middle (hb : Form' B A) {D : Line Y.sp} (hd : Rigid D)
    (g : Map Y surf) (H : Grid q n) (hq : 0 < form A q) :
    ∃ k' : ℕ, Middle (H.move g)
      (B.pull (plus g).hom + D.pull Map.fst.hom)
      (Repeat D (Fin k')) := by
  have hy (y) : fiber (B.pull (plus g).hom + D.pull Map.fst.hom) y =
      B.pull (Map.id + Map.const (g y)).hom := by
    rw [fiber_add, fiber_plus, fiber, ← Line.pull_comp, ← Map.comp_hom, Map.fst_pair,
      hd.pull_const, add_zero]
  refine constant (T := H.exts B) D ?_ (H.pieces_dim hb hq).fd ?_ ?_
  · intro i x
    rw [Rail.target_add, move_target hb.rigid, zero_add, Rail.target, Rail.flag,
      ← Line.pull_comp, ← Map.comp_hom, Map.fst_pair, Map.id_hom, Line.pull_id]
  · intro y; rw [hy]; exact Grid.shift_pieces H B (g y)
  · intro y; rw [hy]; exact Grid.shift_exts H B (g y)

variable [Curve.CoordAPI] [Curve.ThetaAPI] [MulFib] [Tors.PtAPI]

/-- Splitting by comparison with a moving positive grid.
`L` is normally the base change by multiplication. -/
lemma Middle.split {r : Rail Y p m} {L : Line (Y ×ₛ surf).sp} {W : VB Y.sp}
    (he : Middle r L W) (hr : r.Valid)
    (h : ∀ y, Form' (fiber L y) A) (ha : Rise A p m)
    {H : Grid q n} (hh : H.Good) (hx : area p q ≠ 0) (hb : Rise A q n)
    (hB : Form' B A) {D : Line Y.sp} (hd : Rigid D) (g : Map Y surf)
    (e : Pic.cl L = Pic.cl (B.pull (plus g).hom + D.pull Map.fst.hom)) :
    ∃ k' : ℕ, Nonempty (W ≃ᵥ Repeat D (Fin k')) := by
  obtain ⟨k', hm⟩ := H.move_middle hB hd g hb.pos
  have hv := hh.move_valid g
  obtain ⟨e⟩ := Pic.cl_eq.mp e.symm
  exact ⟨k', he.compare (hm.gauge hv e) hr hv hx h ha hb⟩

end OAI.NumberTheory.BSD.C11.G.Cross
