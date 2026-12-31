module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Kit.Residual
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Kit.Lens

/-! # Exam measurement -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open GroupTheory.Langlands

open Function

namespace Kit
open GC (GMod Cx)

variable {E : Point} {W : Nominal E.R}
    {S : Finset VPlace} (K : Kit W) (r : Reel W S)

lemma length_kernel (scale : W.Scale)
    {T : Coef} {B : Type} [AddCommGroup B]
    {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (f : T →+ B) (g : W.val T →ₗ[E.R] Y)
    (h : ∀ t, K.F.map f t = 0 ↔ g (K.see T t) = 0) :
    E.length g.ker = ENNReal.ofReal (logCard f.ker) := by
  let l := K.F.map f.ker.subtype
  have ex : Exact l (K.F.map f) := K.F.exact_map .finite _ _ (fun t ↦
    ⟨fun ht ↦ ⟨⟨t,ht⟩,rfl⟩,by rintro ⟨t,rfl⟩; exact t.2⟩)
  let m := (K.see T).toLinearMap.comp l
  have hi : Injective m := (K.see T).injective.comp (K.F.inj _ Subtype.val_injective)
  have eq : g.ker = LinearMap.range m := by
    ext y
    obtain ⟨y,rfl⟩ := (K.see T).surjective y
    rw [LinearMap.mem_ker, ← h, ex]
    exact ⟨fun ⟨x,e⟩ ↦ ⟨x,congrArg (K.see T) e⟩,
      fun ⟨x,e⟩ ↦ ⟨x,(K.see T).injective e⟩⟩
  rw [eq, E.length_range_of_injective m hi, K.length_obj scale]

open scoped ENNReal

lemma log_nonneg (X : Type) [Finite X] [Nonempty X] : 0 ≤ logCard X :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.card X from Finite.card_pos))

lemma log_count (P A B C : Type) [Finite A] [Nonempty A]
    [Finite B] [Nonempty B] [Finite C] [Nonempty C]
    (h : Nat.card P = Nat.card A * Nat.card B * Nat.card C) :
    Finite P ∧ (ENNReal.ofReal (logCard B) + ENNReal.ofReal (logCard C)).toReal =
      logCard P - logCard A := by
  have a : 0 < Nat.card A := Finite.card_pos
  have b : 0 < Nat.card B := Finite.card_pos
  have c : 0 < Nat.card C := Finite.card_pos
  have p : 0 < Nat.card P := by rw [h]; exact Nat.mul_pos (Nat.mul_pos a b) c
  refine ⟨(Nat.card_pos_iff.mp p).2, ?_⟩
  rw [← ENNReal.ofReal_add (log_nonneg B) (log_nonneg C),
    ENNReal.toReal_ofReal (add_nonneg (log_nonneg B) (log_nonneg C))]
  unfold logCard
  rw [h, Nat.cast_mul, Nat.cast_mul, Real.log_mul, Real.log_mul]
  · abel
  all_goals positivity

def At (b : Album W) (p : ℕ) (N : Level) (D : Coat S) : Prop :=
  ∀ {T : Coef} {l : Lens T D.M} {h : ℝ} {v : ↥S} {J : Finset ℕ}
    {δ : LocalMaps S T D.M},
    Scene S h → 4 ≤ J.card → l.Good D.dye v → D.dye.SplitMod p N →
      l.Describes v δ →
        Finite (Solutions S D.dye δ) ∧
        (E.length (b.exam S h D.dye v l J)).toReal =
          logCard (Solutions S D.dye δ) - logCard D.M

variable {p : ℕ} [Fact p.Prime] {b : Album W} {N N' : Level}

include K in
lemma at_coat (scale : W.Scale) (ex : r.Exhibits b N' p)
    (pt : GC.GlobalTheory p N S) (facts : GC.Detector.Facts S p N N')
    (A : GMod (GS S)) [Finite A] [DiscreteTopology A] :
    At b p N (coat A) := by
  have := pt.nonempty.to_subtype
  intro T l h v J δ sc hj hl a d
  have cmp := K.compared r scale ex facts a
  have : Finite ((GS.locs S).Hc A 1) := (pt.finite_compact (finiteP a) a.split).one
  have one : E.length ((r.geo (coat A)).H 1) =
      ENNReal.ofReal (logCard ((GS.locs S).Hc A 1)) :=
    (E.length_equiv (LinearEquiv.ofBijective (K.alpha r A 1)
      ⟨K.inj_one r A,cmp.1⟩)).symm.trans (K.length_obj scale _)
  have ker t : K.F.map (lensObs A v l hl) t = 0 ↔
      r.obs K.exact (coat A) v l hl (K.see T t) = 0 := by
    rw [← map_eq_zero_iff (K.alpha r A 2) cmp.2, K.alpha_lens, neg_eq_zero]
  rw [ex.count K.exact _ v l hl sc hj, one, K.length_kernel scale _ _ ker]
  exact log_count _ A _ _ (lens_count A v l hl δ d)

include K in
lemma measures (scale : W.Scale) (ex : r.Exhibits b N' p)
    (pt : GC.GlobalTheory p N S) (facts : GC.Detector.Facts S p N N') :
    b.Measures p N S := by
  have all (D : Coat S) : At b p N D := by
    obtain ⟨A,_,_,rfl⟩ := coat_exists D
    exact K.at_coat r scale ex pt facts A
  intro M T a l h v J δ sc hj good hl split d
  exact all ⟨M,a,good⟩ sc hj hl split d

end Kit

theorem solution [GC.Detector.Theory] [GC.GlobalPT] : GCXAPI where
  benchmark b p hp e scale proj N := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨K⟩ := Kit.exists_of e
    obtain ⟨N',_,facts⟩ := GC.Detector.Theory.exists_eventually p N
    apply Filter.eventually_atTop.1
    filter_upwards [GC.GlobalPT.eventually_theory p N, facts, proj N'] with S pt hs hr
    intro boot
    obtain ⟨r,ex⟩ := hr boot
    exact K.measures r scale ex pt.some hs

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
