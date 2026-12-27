module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CostRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol Filter Topology
namespace BSD.Depth
open RankCat

variable {C D : Type*} [Category* C] [Preadditive C] [RankCat C]
    [Category* D] [Preadditive D] [CostCat D]

structure Visible (T : TameSys C) (V : C ⥤ D) : Prop where
  weight {I : Type} {u : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (hX : T.GoodObj u X) (hY : T.GoodObj u Y) (hf : T.GoodMap u f) :
    Weight u 0 (fun i => V.map (f i))
  shrink : ∃ c : ℝ, ∀ {X Y : C} (f : X ⟶ Y), CostShrink (V.map f) (c * rk f)

namespace Visible
variable {T : TameSys C} {V : C ⥤ D} {I : Type} {u w : I → ℝ}


private lemma shrink' {X Y : D} {f : X ⟶ Y} {r} (h : CostShrink f r) (t δ : ℝ) (hd : 0 ≤ δ) :
    ocost f t ≤ ocost f (t+δ) + ENNReal.ofReal r * ENNReal.ofReal (1+δ) := by
  simpa only [add_sub_cancel_right, abs_of_nonneg hd, ENNReal.ofReal_mul h.nonneg,
    add_comm δ] using h.shrink (t+δ) δ

/-- On pushing through V we gain the charge as extra weight;
a loss polynomial in the negative part is even harmless. -/
lemma gain {X Y : I → C} {f : ∀ i, X i ⟶ Y i} {b : I → ℝ}
    (hV : Visible T V) (hc : Charged u w f)
    (hf : Weight (fun i => |u i| + |(w i)⁻|) b (fun i => V.map (f i))) :
    Weight u (fun i => b i + w i) (fun i => V.map (f i)) := by
  obtain ⟨c,hc'⟩ := hV.shrink
  obtain ⟨p,hp⟩ := hc
  refine (Weight.rank_gain hf (fun i => shrink' (hc' _))
    (p.comp (Growth.id + Growth.const c)) ?_).of_le fun i => ?_
  · intro i k hk hw
    rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, Growth.const_apply,
      max_eq_right (show 0 ≤ |u i| + k by linarith [abs_nonneg (u i)]), add_assoc,
      abs_of_nonneg (negPart_nonneg _), negPart_def, lt_max_iff] at hw
    have hr : rk (f i) ≤ Real.exp (-(k+|c|)) := by
      by_contra! hr
      exact (hw.resolve_right (not_lt.mpr (p.nonneg _))).not_ge
        (hp i _ (by linarith [abs_nonneg c]) hr)
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ ≤ Real.exp |c| * Real.exp (-(k+|c|)) := by
         refine mul_le_mul ?_ hr (rk_nonneg _) (Real.exp_pos _).le
         linarith [Real.add_one_le_exp |c|, le_abs_self c]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · linarith [neg_le_negPart (w i), le_abs_self (w i)⁻]

lemma of_charge {X Y : I → C} {f : ∀ i, X i ⟶ Y i} (hV : Visible T V)
    (hX : T.GoodObj u X) (hY : T.GoodObj u Y) (hf : T.GoodMap u f)
    (hc : Charged u w f) :
    Weight u w (fun i => V.map (f i)) := by
  simpa using hV.gain hc ((hV.weight hX hY hf).mono (by growth_bound))


variable [T.Law]

section

variable {X Y : I → DSeq C} {l : I → Label} {F : ∀ i, Mat (X i) (Y i)}

lemma pwt_of_charge (hV : Visible T V) (hl : Regular u l)
    (hX : RTame T u X) (hY : RTame T u Y)
    (hf : T.GoodMap (Entry.param u) (fun e : MEntry X Y => F e.i e.y e.x))
    (hc : Charged (Entry.param u) (fun e => w e.i + (l e.i).phi e.dx e.dy)
      (fun e : MEntry X Y => F e.i e.y e.x)) :
    PWt u l w (fun i => (F i).map V) :=
  ⟨hX.format,hY.format,hl,of_weight
    (hV.of_charge (hX.entry_src .L Y) (hY.entry_tgt .L X) hf hc)⟩

lemma pwt (hV : Visible T V) (hl : Regular u l) (hf : RWt T .L u l F) :
    PWt u l 0 (fun i => (F i).map V) :=
  hV.pwt_of_charge hl hf.source hf.target hf.entries (by simpa using hf.charge)


omit [T.Law] in
lemma debt {x y : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (hV : Visible T V) (hl : RRegular u l)
    (hc : Charged u (fun i => (l i).phi (x i) (y i)) f)
    (hf : Weight (fun i => u i + (x i)⁻) 0 (fun i => V.map (f i))) :
    Debt u x y (fun i => (l i).phi (x i) (y i)) (fun i => V.map (f i)) := by
  let v := fun i => |u i| + |(x i)⁻|
  let p := fun i => (l i).phi (x i) (y i)
  let r := fun i => |v i| + |(p i)⁻|
  have hu : Poly v u := by unfold v; growth_bound
  have hv : Poly r v := by unfold r; growth_bound
  have hx : Poly v (fun i => (x i)⁻) := by unfold v; growth_bound
  have hp : Poly r p :=
    ((show Poly r (fun i => (p i)⁻) by unfold r; growth_bound).neg).congr fun i =>
      neg_eq_iff_eq_neg.mpr (negPart_of_nonpos ((l i).phi_nonpos ..))
  have hy := Label.poly_negPart (hx.mono hv)
    (hl.exp_b.mono (hu.mono hv)) (hl.poly_K.mono (hu.mono hv)) hp
  intro P
  have hw : Weight r (fun i => -P (y i)⁻) (fun i => V.map (f i)) :=
    (hf.mono ((hu.add hx).mono hv)).of_le_add (hy.growth P) fun i => by simp
  exact (hV.gain (hc.mono hu) hw).of_le fun i => by rw [sub_eq_add_neg, add_comm]


lemma mixed (hV : Visible T V) (hl : RRegular u l) (hf : RWt T .H u l F) :
    MixedWt u l 0 (fun i => (F i).map V) := by
  refine ⟨hf.source.format,hf.target.format,hl.toRegular,?_⟩
  simp only [Pi.zero_apply, zero_add]
  exact hV.debt ((hl.reindex (fun e : MEntry X Y => e.i)).mono (Entry.poly u)) hf.charge
    (hV.weight (hf.source.entry_src .H _) (hf.target.entry_tgt .H _) hf.entries)

end

omit [T.Law] in
lemma tends {X Y : C} {f : I → (X ⟶ Y)} {l : Filter I} (hV : Visible T V)
    (hw : Weight 0 0 (fun i => V.map (f i))) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => V.map (f i)) l (𝓝 0) := by
  obtain ⟨c,hc⟩ := hV.shrink
  refine Weight.tendsto_zero_of_shrink hw (fun _ => shrink' (hc _)) ?_
  simpa using ENNReal.tendsto_ofReal (((RankCat.continuous_rk.tendsto 0).comp hf).const_mul c)

variable [V.Additive] [T.RankComplete]


section

variable {r : Regime} {X Y Z : DSeq C} {a b : Label}

omit [V.Additive] [T.RankComplete] in
/-- On a *uniformly bounded* family of matrices, rank convergence of entries
to zero entails cost convergence. -/
lemma tends_entry (hV : Visible T V) {F : I → Mat X Y}
    (hf : RWt T r 0 (fun _ => a) F)
    {y : Y.ι} {x : X.ι} {l : Filter I}
    (h : Tendsto (fun i => F i y x) l (𝓝 0)) :
    Tendsto (fun i => V.map (F i y x)) l (𝓝 0) :=
  hV.tends
    (((hV.weight (hf.source.entry_src r _) (hf.target.entry_tgt r _) hf.entries).reindex
      (fun i => ⟨i,x,y⟩)).mono (by
        simp only [Entry.rparam, Entry.param, Pi.zero_apply, Entry.dx, Entry.dy]
        exact Poly.const ..)) h

variable {F : Mat X Y} {G : Mat Y Z}

lemma hasComp (hV : Visible T V) (hf : RBound T r a F) (hg : RBound T r b G) :
    (F.map V).HasComp (G.map V) ((F.comp G).map V) := by
  classical
  let f (s : Finset Y.ι) : Mat X Y := Mat.of fun y x => if y ∈ s then F y x else 0
  have hf' : RWt T r 0 (fun _ => a) f :=
    (hf.const 0).mask fun s y x => by by_cases h : y ∈ s <;> simp [f,h]
  have hdiff := (hf'.comp (hg.const _) (.const ..) (.const ..)).sub ((hf.comp hg).const _)
  intro z x

  change HasSum (fun y : Y.ι => V.map (F y x) ≫ V.map (G z y))
    (V.map ((F.comp G) z x))
  have eqn (s) : ((f s).comp G) z x = ∑ y ∈ s, F y x ≫ G z y := by
    rw [Mat.comp_apply, tsum_eq_sum (s := s) (fun _ hs => by simp [f,hs])]
    exact Finset.sum_congr rfl fun _ hy => by simp [f,hy]
  have h : Tendsto (fun s => ((f s).comp G - F.comp G) z x) atTop (𝓝 0) := by
    simp only [Mat.sub_apply, eqn, tendsto_sub_nhds_zero_iff]
    exact (hf.pair hg).hasComp z x
  have := hV.tends_entry hdiff h
  simp only [Mat.sub_apply, eqn, Functor.map_sub, Functor.map_sum, Functor.map_comp,
    tendsto_sub_nhds_zero_iff] at this
  exact this

lemma map_comp (hV : Visible T V) (hf : IsRMap T r F) (hg : IsRMap T r G) :
    (F.comp G).map V = (F.map V).comp (G.map V) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  exact (hV.hasComp hf hg).eq.symm

end


def propFunctor (hV : Visible T V) : RCat T .L ⥤ PropCat D where
  obj X := (X.seq.map V.obj).prop
  map f := ⟨f.mat.map V, let ⟨a,hf⟩ := f.rbound; ⟨a,(),hV.pwt (.const ..) hf⟩⟩
  map_id _ := MatSystem.hom_ext (Mat.map_id V)
  map_comp f g := MatSystem.hom_ext (hV.map_comp f.good g.good)

lemma propFunctor_map (hV : Visible T V) {X Y} (f : X ⟶ Y) :
    (hV.propFunctor.map f).mat = f.mat.map V := rfl

instance (hV : Visible T V) : hV.propFunctor.Additive where
  map_add {_ _ f g} := MatSystem.hom_ext (Mat.map_add V f.mat g.mat)

instance [V.Faithful] (hV : Visible T V) : hV.propFunctor.Faithful where
  map_injective h := MatSystem.hom_ext
    (Mat.map_injective V (congrArg MatSystem.Hom.mat h))

variable [Linear ℝ D] [CostLinear ℝ D]

def mixedFunctor (hV : Visible T V) : RCat T .H ⥤ MixedCat D where
  obj X := (X.seq.map V.obj).mixed
  map f := ⟨f.mat.map V, let ⟨a,hf⟩ := f.rbound; ⟨a,hV.mixed (.const ..) hf⟩⟩
  map_id _ := MatSystem.hom_ext (Mat.map_id V)
  map_comp f g := MatSystem.hom_ext (hV.map_comp f.good g.good)

lemma mixedFunctor_map (hV : Visible T V) {X Y} (f : X ⟶ Y) :
    (hV.mixedFunctor.map f).mat = f.mat.map V := rfl

instance (hV : Visible T V) : hV.mixedFunctor.Additive where
  map_add {_ _ f g} := MatSystem.hom_ext (Mat.map_add V f.mat g.mat)

instance [V.Faithful] (hV : Visible T V) : hV.mixedFunctor.Faithful where
  map_injective h := MatSystem.hom_ext
    (Mat.map_injective V (congrArg MatSystem.Hom.mat h))

end Visible
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
