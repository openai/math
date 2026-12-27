module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Overflow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost

/-!
# Weight calculus on abstract Ports

A Board induces a cost category by transporting to genuine Ban objects
(furthermore complexification has bounded loss). Use
`open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Weights`. Caution: while scoped, one can get
two topology instances on homs! Here we need not reason about topology.

Includes code adapted from P3.Spec.SiteAlphabet and P4.Spec.Board,
for transport in the other direction.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open CategoryTheory Limits Opposite BSDSpec Laurent Ports P3.Vol
open scoped ENNReal

variable {P : Plaza} {k : Type} [RCLike k]

namespace Realize
open Probe RAb

/-! Regard an abstract Alphabet as a full subcategory of reduced
sheaves (over a saturated entropy probe). -/
variable (S : TestSite)

private abbrev probe : Probe where
  C := S.T
  cat := S.category
  k := {
    nonempty_hom := S.nonempty_hom
    term := S.term
    term_unique := S.term_unique
    prod := S.prod
    fst := S.fst
    snd := S.snd
    pair := S.pair
    pair_fst := S.pair_fst
    pair_snd := S.pair_snd
    prod_ext := S.prod_ext
    silent := S.silent
    silent_pre := S.silent_pre
    silent_post := S.silent_post
    silent_pair := S.silent_pair
    silent_term := S.silent_term
    fiber := S.fiber
    ι := S.ι
    mono_ι := S.mono_ι
    silent_fiber := S.silent_fiber
    lift_exists := S.lift_exists
    quiet_unitFiber := S.quiet_unitFiber
  }
  loss := S.loss
  loss_iso := S.loss_iso
  loss_comp := S.loss_comp
  loss_pair := S.loss_pair

local instance : (probe S).Saturated := ⟨S.tails, S.cone⟩

theorem loc_iff {U : (probe S).C} (s : Sieve U) :
    s ∈ S.J U ↔ Loc (fun f => s f) := by
  rw [S.cover]
  constructor
  · rintro ⟨sil, zero⟩
    refine ⟨fun {_} => sil _, fun f => nonpos_iff_eq_zero.mp ?_⟩
    calc
      _ ≤ cost (fun g => s (g ≫ f)) :=
        cost_mono (fun _ h _ a => s.downward_closed h a)
      _ = 0 := zero _ f
  · intro h
    exact ⟨@h.silent, fun _ f => (h.res f).cost_zero⟩

theorem top_eq : (probe S).top = S.J := by
  ext U s
  exact (mem_top s).trans (loc_iff S s).symm

variable (L : Alphabet P)

abbrev realizeObj (X : P.Δ) : (probe L.S).RAb where
  toPreAb := PreAb.ofPresheaf (L.F.obj X).obj
  sheaf := by
    rw [PreAb.isSheaf_iff, top_eq]
    exact (L.F.obj X).property
  reduced h := L.reduced X _ h

@[instance_reducible]
def realize : P.Δ ⥤ (probe L.S).RAb where
  obj := realizeObj L
  map f := PreAb.ofNat (L.F.map f).hom
  map_id X := by rw [L.F.map_id]; rfl
  map_comp _ _ := by rw [L.F.map_comp]; rfl

attribute [local instance] Alphabet.full Alphabet.faithful Alphabet.lim

local instance : (realize L).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := L.F.map_surjective (X := X) (Y := Y) ⟨f.toNat⟩
    refine ⟨g, ?_⟩
    simp only [realize]
    rw [hg]; rfl

local instance : (realize L).Faithful where
  map_injective {X Y _ _} h :=
    L.F.map_injective (congrArg (fun (i : (realize L).obj X ⟶ (realize L).obj Y) =>
      (⟨i.toNat⟩ : L.F.obj X ⟶ L.F.obj Y)) h)

local instance : (realize L).Additive where
  map_add {X Y f g} := by
    have := L.F.additive_of_preserves_binary_products
    simp only [realize]
    rw [L.F.map_add]; rfl

variable {L}

/-! An abstract gauge displays a genuine Banach structure. -/
section Gauge

variable {X : P.Δ} (G : BanGauge L k X)

theorem to_sieve {U : (probe S).C} (p : {V : (probe S).C} → (V ⟶ U) → Prop)
    (h : Loc p) : ∃ s ∈ S.J U, ∀ V (a : V ⟶ U), s a → p a :=
  ⟨⟨fun _ a => Persistent p a, fun e b => e.res b⟩,
   (loc_iff S _).mpr h.persistent, fun _ _ e => Persistent.now e⟩

abbrev translate (r : ℝ) : ((realize L).obj X).Part where
  has := G.ball r
  zero := G.zero _ _
  res a := G.restrict a
  of_loc h := by
    obtain ⟨s, hs, e⟩ := to_sieve L.S _ h
    exact G.local_ _ _ s hs e

theorem translate_nonpos {r : ℝ} (hr : r ≤ 0) :
    translate G r = ⊥ :=
  le_bot_iff.mp fun _ x => G.nonpos x hr

theorem translate_inter (r : ℝ) :
    (⨅ s, ⨅ (_ : r < s), translate G s) = translate G r := by
  ext U x
  simp only [Part.iInf_apply]
  exact (G.closed r x).symm

@[instance_reducible]
def fromGrid : Banach k ((realize L).obj X) where
  scalar := (Scalars.ofRingHom G.scalar).map (realize L)
  ball := translate G
  ball_nonpos := translate_nonpos G
  neg_ball r := by
    ext U x
    exact ⟨fun h => neg_neg (x : Sec L X U) ▸ G.neg h, G.neg⟩
  add_ball hr hs := Part.add_le_iff.mpr fun _ _ _ => G.add hr hs
  sep := (translate_inter G 0).trans (translate_nonpos G le_rfl)
  exhaust := by
    refine top_unique fun U x _ => (Part.iSup_apply ..).mpr ?_
    obtain ⟨s, hs, he⟩ := G.exhaust x
    exact ((loc_iff L.S _).mp hs).mono fun a ha => he _ a ha
  complete _ x := G.complete x
  rightCont := translate_inter G
  scalar_ball a _ := fun _ _ => G.scale a

end Gauge

/-! Thus the Board sits fully faithfully and linearly in genuine Ban.
The costs agree on the nose; transport the entire cost calculus. -/
variable (B : Board L k)

theorem linear {X Y : B.C} (f : X ⟶ Y) :
    (Scalars.ofRingHom (B.gauge X).scalar).Inter
      (Scalars.ofRingHom (B.gauge Y).scalar) (B.draw.map f) := by
  intro a
  change (B.gauge X).scalar _ ≫ _ = _ ≫ (B.gauge Y).scalar _
  rw [← B.draw_scalar, ← B.draw_scalar, ← B.draw.map_comp, ← B.draw.map_comp,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

@[instance_reducible]
def model : B.C ⥤ Ban k (probe L.S) where
  obj X := ⟨_, fromGrid (B.gauge X)⟩
  map f := ⟨(realize L).map (B.draw.map f), (linear B f).map _⟩
  map_id X := Ban.hom_ext ((B.draw ⋙ realize L).map_id X)
  map_comp f g := Ban.hom_ext ((B.draw ⋙ realize L).map_comp f g)

local instance : (model B).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := (realize L).map_surjective (X := B.draw.obj X)
      (Y := B.draw.obj Y) f.hom
    obtain ⟨h, rfl⟩ := B.lift X Y g fun a => by
      apply (realize L).map_injective
      rw [Functor.map_comp, Functor.map_comp, hg]
      exact f.linear a
    exact ⟨h, Ban.hom_ext hg⟩

local instance : (model B).Faithful where
  map_injective h := (B.draw ⋙ realize L).map_injective (congrArg Ban.Hom.hom h)

local instance : (model B).Additive where
  map_add {_ _ f g} := Ban.hom_ext ((B.draw ⋙ realize L).map_add (f := f) (g := g))

local instance : (model B).Linear k where
  map_smul {X Y} f r := by
    refine Ban.hom_ext ?_
    rw [Ban.smul_hom]
    change (realize L).map (B.draw.map (r • f)) =
      (realize L).map (B.draw.map f) ≫ (realize L).map ((B.gauge Y).scalar r)
    rw [← Functor.map_comp, ← B.draw_scalar, ← B.draw.map_comp,
      Linear.comp_smul, Category.comp_id]

theorem cost_eq {X Y : B.C} (f : X ⟶ Y) (t : ℝ) :
    B.cost f t = ocost ((model B).map f) t := by
  rw [B.cost_eq, Ban.ocost_preimage]
  unfold h
  simp only [Part.cost, Part.preimage_apply, ← PreAb.Hom.natural]
  rfl

@[expose, instance_reducible] public def costCat : CostCat B.C where
  ocost := B.cost
  ocost_neg f t := by rw [cost_eq, cost_eq, Functor.map_neg, ocost_neg]
  ocost_zero t := by rw [cost_eq, Functor.map_zero, ocost_zero]
  ocost_id X _ ht := by rw [cost_eq, (model B).map_id]; exact ocost_id _ ht
  ocost_add f g _ _ _ h := by
    simp only [cost_eq, Functor.map_add]; exact ocost_add _ _ h
  ocost_comp f g s t := by
    simp only [cost_eq, Functor.map_comp]; exact ocost_comp _ _ _ _
  ocost_mono f _ _ h := by rw [cost_eq, cost_eq]; exact ocost_mono _ h
  ocost_sep f h := by
    apply (model B).map_injective
    rw [Functor.map_zero]
    simp only [cost_eq] at h
    exact ocost_sep _ h
  ocost_tendsto f := by rw [funext (cost_eq B f)]; exact ocost_tendsto _
  ocost_series f h := by
    simp only [cost_eq, Functor.map_sub] at h ⊢
    obtain ⟨g,hg⟩ := ocost_series (fun n => (model B).map (f n)) h
    obtain ⟨g,rfl⟩ := (model B).map_surjective g
    exact ⟨g,hg⟩

attribute [local instance] costCat

public theorem costLinear : CostLinear k B.C where
  ocost_smul a f _ _ h := by
    change B.cost _ _ ≤ B.cost _ _
    rw [cost_eq, cost_eq, Functor.map_smul]
    exact ocost_smul a _ h

/-! Complexification: spend twice, on the real and imaginary parts. -/

section Chamber

variable {U V : L.S.T}

section
variable {X Y Z : P.Δ}

theorem comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Sec L X U) :
    readout L (f ≫ g) x = readout L g (readout L f x) := by
  unfold readout
  rw [L.F.map_comp]
  rfl

theorem natural (f : X ⟶ Y) (a : V ⟶ U) (x : Sec L X U) :
    res L a (readout L f x) = readout L f (res L a x) :=
  ((realize L).map f).natural a x

theorem readout_sub (f g : X ⟶ Y) (x : Sec L X U) :
    readout L (f - g) x = readout L f x - readout L g x := by
  change ((realize L).map (f - g)) x = _
  rw [Functor.map_sub]
  rfl

end

variable (C : Chamber L) {X Y : C.R.C}

theorem split {r : ℝ} {x : Sec L (C.Z.draw.obj (C.cplx.obj X)) U}
    (hx : C.Z.ball (C.cplx.obj X) r x) :
    C.R.ball X r (readout L (C.re.app X) x) ∧
    C.R.ball X r (readout L (C.im.app X) x) := by
  rw [C.ball] at hx
  constructor
  · specialize hx 1 (by simp)
    have h1 : C.Z.scalar (C.cplx.obj X) 1 = 𝟙 _ :=
      map_one (C.Z.gauge _).scalar
    erw [← comp, h1, Category.id_comp] at hx
    exact hx
  · specialize hx (-Complex.I) (by simp)
    have h0 : C.R.scalar X (-Complex.I).re = 0 := by
      simp
    have h1 : C.R.scalar X (-Complex.I).im = -𝟙 _ := by
      simp [Board.scalar]
    erw [← comp, C.scalar_re, h0, h1, comp_zero, Preadditive.comp_neg, Category.comp_id,
      zero_sub, neg_neg] at hx
    exact hx

theorem join {r s : ℝ} (hr : 0 ≤ r) (hs : r + r ≤ s)
    (x : Sec L (C.Z.draw.obj (C.cplx.obj X)) U)
    (h₁ : C.R.ball X r (readout L (C.re.app X) x))
    (h₂ : C.R.ball X r (readout L (C.im.app X) x)) :
    C.Z.ball (C.cplx.obj X) s x := by
  rw [C.ball]
  intro c hc
  erw [← comp, C.scalar_re, readout_sub, comp, comp, sub_eq_add_neg]
  have h := (C.R.gauge X).add (by positivity) (by positivity)
    ((C.R.gauge X).scale c.re h₁) ((C.R.gauge X).neg ((C.R.gauge X).scale c.im h₂))
  have le : ‖c.re‖ * r + ‖c.im‖ * r ≤ s :=
    (add_le_add
      (mul_le_of_le_one_left hr ((Complex.abs_re_le_norm c).trans_eq hc))
      (mul_le_of_le_one_left hr ((Complex.abs_im_le_norm c).trans_eq hc))).trans hs
  exact ((C.R.gauge X).closed _ _).mpr fun a ha =>
    ((C.R.gauge X).closed _ _).mp h a (le.trans_lt ha)

theorem apply_le (f : X ⟶ Y) (t : ℝ)
    (π : C.cplx ⋙ C.Z.draw ⟶ C.R.draw)
    (x : Sec L (C.Z.draw.obj (C.cplx.obj X)) U)
    (hx : C.R.ball X 1 (readout L (π.app X) x)) :
    L.S.cost (fun a => C.R.ball Y (Real.exp t)
      (readout L (π.app Y) (res L a (readout L (C.Z.draw.map (C.cplx.map f)) x)))) ≤
        C.R.cost f t := by
  rw [C.R.cost_eq]
  refine le_iSup_of_le U (le_iSup_of_le (readout L (π.app X) x) (le_iSup_of_le hx ?_))
  apply cost_mono (P := probe L.S)
  intro _ a ha
  erw [← natural, ← comp, π.naturality f, comp]
  exact ha

theorem res_comp {Z : P.Δ} {W : L.S.T} (a : V ⟶ U) (b : W ⟶ V) (x : Sec L Z U) :
    res L (b ≫ a) x = res L b (res L a x) := ((realize L).obj Z).res_comp _ _ x

theorem complex_bound (f : X ⟶ Y) (t : ℝ) :
    C.Z.cost (C.cplx.map f) (t+1) ≤ C.R.cost f t + C.R.cost f t := by
  rw [C.Z.cost_eq]
  refine iSup_le fun U => iSup_le fun x => iSup_le fun hx => ?_
  refine le_trans ?_ (add_le_add_left (apply_le C f t C.re x (split C hx).1) _)
  apply cost_bind (P := probe L.S)
  intro V a ha
  have hv := (C.Z.gauge _).restrict a hx
  refine le_trans ?_ (apply_le C f t C.im (res L a x) (split C hv).2)
  apply cost_mono
  intro W b hb
  rw [res_comp]
  refine join C (Real.exp_pos t).le ?_ _ ?_ ?_
  · rw [Real.exp_add, ← mul_two]
    gcongr
    rw [← one_add_one_eq_two]
    exact Real.add_one_le_exp 1
  · erw [← natural]
    exact (C.R.gauge Y).restrict b ha
  · rw [natural _ a]; exact hb

end Chamber

end Realize

public section

/-! ## Interface

Thus we have all the stability properties of family Weights on a Board.
Here is the bridge from the spec notion `Board.Weigh` and a variant from
`Overflow.Cost`, as well as the transfer under complexification.
-/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Weights
attribute [scoped instance] Realize.costCat Realize.costLinear
end Weights
open scoped Weights

theorem lg_eq_ell : lg = ell := rfl

variable {ι : Type*} {u w : ι → ℝ} {L : Alphabet P}

section Board
variable {B : Board L k}

theorem ocost_eq_cost {X Y : B.C} (f : X ⟶ Y) : ocost f = B.cost f := rfl

theorem weigh_iff {X Y : ι → B.C} {F : ∀ i, X i ⟶ Y i} :
    B.Weigh u w F ↔ Weight u w F := by
  rw [weight_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨(2 + Growth.id)^n, fun i r hr => ?_⟩
    have hh : 0 ≤ |u i| + r := by positivity
    simpa [hh, ocost_eq_cost] using h i r hr
  · rintro ⟨G, h⟩
    obtain ⟨n, hn⟩ := G.power
    exact ⟨n, fun i r hr =>
      (ocost_mono _ (by gcongr; exact hn _ (by positivity))).trans (h i r hr)⟩

end Board

section Grain
variable {B : Board L ℝ} {r : ι → ℝ} {x y : ι → ℤ} {X Y : ι → Grain B}
  {F : ∀ i, (X i).Map (Y i)}

theorem cost_iff :
    (∃ n, ∀ i, Overflow.Cost n (r i) (x i) (y i) (F i)) ↔
      Weight (fun i => |r i| + ell (x i) + ell (y i)) (fun _ => 0)
        (fun i => (F i).arch) := by
  have hx (i) : 0 ≤ |r i| + ell (x i) + ell (y i) :=
    add_nonneg (add_nonneg (abs_nonneg _) (ell_nonneg _)) (ell_nonneg _)
  rw [← weigh_iff]
  simp only [Board.Weigh, zero_add, abs_of_nonneg (hx _), Overflow.Cost, lg_eq_ell]

theorem weight_of_cost {n : ℕ} (h : ∀ i, Overflow.Cost n (r i) (x i) (y i) (F i))
    (hr : Poly u r) (hx : Moderate u fun i => (x i : ℝ))
    (hy : Moderate u fun i => (y i : ℝ)) :
    Weight u (fun _ => 0) (fun i => (F i).arch) :=
  (cost_iff.mp ⟨n, h⟩).mono ((hr.abs.add hx).add hy)

end Grain

theorem weight_complex (C : Chamber L) {X Y : ι → C.R.C} {F : ∀ i, X i ⟶ Y i}
    (hf : Weight u w F) :
    Weight u w (fun i => C.cplx.map (F i)) := by
  apply ScaledWeight.of_test
  intro κ v r hu h hh _
  obtain ⟨p,hp,_,le⟩ := hf.test r hu (fun i => h i + 1) (hh.add (.const _ _))
  refine ⟨_, hp.add (.const _ 1), fun i => ?_⟩
  simp only [scale_zero, one_mul] at le ⊢
  rw [← add_assoc]
  apply (Realize.complex_bound _ _ _).trans
  apply (add_le_add (le i) (le i)).trans
  simpa only [one_mul] using ScaledWeight.add_allowance (h := h i) le_rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
