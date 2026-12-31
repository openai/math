module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Echoes
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Rows
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.TempJoint
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.PiRank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Kernel
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Levels

/-!
# Independence from singleton replay

A relation in the column scores transfers to a relation between
zoom threads; this uses that the digit map at each prefix is additive
on its ice domain. In singleton replay we have a quantitative
independence property, shrinking such a relation to the inverse
pitch scale in the zoom inputs. We conclude using temperature,
the faithful test for maps of finite rank clouds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter Scale Amp Concerto
open scoped NNReal ENNReal

set_option autoImplicit false

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {L : ACloud E X} {C : Concerto E Amp.w} {H : Type} [Fintype H]

variable {act : Finset ℕ} {e : H → L.tame →ₗ[E.R] C.Score} {P : Tactus C}

section

variable {t : Unit} [Epoch t] {U : Zoom E} {I : Batch}

private lemma sum_thread {F : Cascade C U I} (flow : F.Flowing P)
    {z : H → C.Signal U I} {q : H → ∀ s, F.Thread s}
    (a : ∀ i, F.Accepts (z i) (q i))
    (b : ∀ i s k, Fine k → C.Low room (C.pre s k (z i)))
    (total : ∑ i, z i = 0) : ∑ i, q i = 0 := by
  funext s
  refine flow.peek_ext (fun k hk => ?_)
  let D := U.ice (C.choir I s k) room
  let g := AddMonoidHom.ofMapSub (fun x : D => F.digit s k x)
    (fun x y => flow.digit_sub hk x.property y.property)
  let p (i) : D := ⟨_, b i s k hk⟩
  have p0 : ∑ i, p i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, C.pre s k (z i) = 0
    rw [← map_sum, total, map_zero]
  rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero]
  exact (Finset.sum_congr rfl (show ∀ i ∈ Finset.univ, F.peek s k (q i s) = g (p i)
    from fun i _ => a i s k hk)).trans (by rw [← map_sum, p0, map_zero])

private lemma shrink {x : U.Obj (fun _ => X)} (fin : L.rank ≠ ∞)
    (h : U.target.h {x} (U.ice (fun _ => L) pitch⁻¹) = 0) : x ∈ L.cold U := by
  have q : 0 < Q.intReal := by growth [Q_pos]
  unfold ACloud.cold
  rw [← L.ice_eq_of_mul U fin (div_pos q pitch_pos),
    div_mul_eq_mul_div, mul_inv_cancel₀ q.ne', one_div]
  · exact (L.zoom_full U).stone.reflect (L.ice_compact U fin _) h rfl
  · growth [pitch_log_lower, pitch_le, pitch_pos, Q_pos, huge_N]

private abbrev one : Batch where
  idx _ := Unit
  first _ := ()
  small := by simp; exact qp_std 1

variable {Y : Type} [AddCommGroup Y] [Module E.R Y] (A : ACloud E Y)

/-- Test relations among columns on any common source of finite rank.
The column input maps on that source must vanish. -/
private lemma no_relation {F : Cascade C U one} (flow : F.Flowing P)
    (echo : Echoes act e F) (fin : L.rank ≠ ∞) (fa : A.rank ≠ ∞)
    (g : H → A.tame →ₗ[E.R] L.tame) (rel : ∀ a, ∑ i, e i (g i a) = 0)
    (j : H) : g j = 0 := by
  -- Also as maps into a singleton batch; test for vanishing on temperature.
  let S := ACloud.pi (fun _ : Unit => L)
  have fs : S.rank ≠ ∞ := by simpa [S, ACloud.pi_rank] using fin
  let v (i) := LinearMap.pi (fun _ : Unit => g i)
  let w (i) : A.tame →ₗ[E.R] S.tame :=
    (ACloud.piFinite _).symm.toLinearMap ∘ₗ v i
  suffices A.tmap U S (w j) = 0 by
    have h := (A.tmap_eq_zero_iff U S (w j) fa fs).mp this
    exact LinearMap.ext (fun a => Subtype.ext (congrArg (fun x : S.tame => x.val ())
      (LinearMap.congr_fun h a)))
  refine LinearMap.ext (fun z => ?_)
  obtain ⟨a,rfl⟩ := A.pack_surjective U z
  rw [A.tmap_pack, LinearMap.zero_apply, S.pack_eq_zero]
  -- Use this temperature input (`a`) to make test inputs in the batch.
  -- Testing tmap by pack amounts to testing wmap for cold membership.
  let b : U.tame (fun _ => A) := ⟨_, A.warm_tame U a⟩
  let c := (U.tameEquiv _).symm b
  have bc : ∀ᶠ ω in U.env, U.rep a.val ω = (U.rep c ω).val := by
    have h := U.rep_tameEquiv _ c
    rw [show U.tameEquiv _ c = b from LinearEquiv.apply_symm_apply ..] at h
    exact h
  let x (i) : Chorus U one (fun _ => L.tame) := U.lin (fun _ => v i) c
  have rep (i) : ∀ᶠ ω in U.env, ∀ k, U.rep (x i) ω k = g i (U.rep c ω) :=
    (U.rep_lin (fun _ => v i) c).mono (fun ω h k => congrFun h k)
  have eq (i) : input L U one (x i) = (A.wmap U S (w i) a).val := by
    apply U.ext
    filter_upwards [A.rep_wmap U S (w i) a,
      rep_row U (fun _ => L.tame.subtype) (x i), rep i, bc] with ω ⟨p,h⟩ d f t
    funext k
    rw [d, f, h, show (⟨_,p⟩ : A.tame) = U.rep c ω from Subtype.ext t]
    rfl
  -- These inputs realize the wmap outputs; in particular, they are
  -- bounded as required for querying Echoes.
  obtain ⟨q,-,accept,low,test⟩ := echo x fun i => by
    rw [eq]
    exact U.ice_mono _ one_le_room (A.wmap U S (w i) a).property
  -- The thread sum is going to be zero; cold then follows by Echoes.
  apply shrink fs
  rw [← eq]
  refine test (fun _ => inferInstance) (sum_thread flow accept low ?_) j
  let p (i) := row U one (fun _ => e i) (x i)
  have rp (i) : ∀ᶠ ω in U.env, ∀ k, U.rep (p i) ω k = e i (g i (U.rep c ω)) := by
    filter_upwards [rep i, rep_row U (fun _ => e i) (x i)] with ω h d
    exact fun k => (d k).trans (congrArg _ (h k))
  apply U.ext
  filter_upwards [rep_chorus_sum U .univ p, eventually_all.mpr rp,
    U.rep_zero (X := fun n => one n → C.Score)] with ω h d k
  change U.rep (∑ i, p i) ω = _
  rw [h,k]
  funext u
  rw [Finset.sum_apply, Pi.zero_apply]
  exact (Finset.sum_congr rfl (fun i _ => d i u)).trans (rel _)

end

lemma SameTune.independent (ok : SameTune act e P)
    (fin : L.rank ≠ ∞) (bound : ∀ i z, e i z ∈ (ACloud.pi C.line).tame)
    (z : H → L.tame) (h : ∑ i, e i (z i) = 0) : z = 0 := by
  -- Apply no_relation with the kernel cloud as common source.
  let Ls := fun _ : H => L
  let M := ACloud.pi Ls
  let B := fun _ : Unit => ACloud.pi C.line
  let f := ∑ i, e i ∘ₗ ACloud.eval Ls i
  let tests (_ : Unit) := f.codRestrict (B ()).tame (by
    intro x
    rw [show f x = ∑ i, e i (ACloud.eval Ls i x) from LinearMap.sum_apply ..]
    exact Submodule.sum_mem _ (fun _ _ => bound _ _))
  let A := M.annihilator B tests
  let j := Submodule.inclusion (M.annihilator_tame_le B tests)
  let g (i) : A.tame →ₗ[E.R] L.tame := ACloud.eval Ls i ∘ₗ j
  have rel (a : A.tame) : ∑ i, e i (g i a) = 0 := by
    have s : f (j a) = 0 :=
      congrArg Subtype.val ((M.annihilator_tame B tests (j a)).mp a.property ())
    unfold f at s
    rw [LinearMap.sum_apply] at s
    exact s
  have fa : A.rank ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (M.annihilator_rank B tests)
    rw [ACloud.pi_rank]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => fin)
  let x : M.tame := (ACloud.piFinite Ls).symm z
  have hx : x.val ∈ A.tame := by
    apply (M.annihilator_tame B tests x).mpr
    intro _
    apply Subtype.ext
    change f x = 0
    unfold f
    rw [LinearMap.sum_apply]
    exact h
  let := Epoch.standard
  obtain ⟨U,F,flow,echo⟩ := ok one
  exact funext (fun i => LinearMap.congr_fun
    (no_relation A flow echo fin fa g rel i) (⟨_,hx⟩ : A.tame))

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
