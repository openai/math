module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ClosedImage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Products


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} {X Y : P.RAb}

open Opposite Filter
open scoped Topology

lemma Balls.complete_of_small (C : Balls Y) (B : Gauge X) (f : X ⟶ Y) [Mono f]
    {d : ℝ} (hd : 0 < d) (h : ∀ r, r < d → C.ball r = (B.ball r).image f) :
    C.Complete := by
  intro U y r hr hs hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hd))
  have aux (n : ℕ) : ∃ δ, B.ball (r (n+N)) δ ∧ f δ = y (n+N+1) - y (n+N) := by
    rw [← Part.image_apply_of_mono, ← h _ (hN _ (by omega))]
    exact hy _
  choose δ hδ hδ' using aux
  let x (n : ℕ) := ∑ i ∈ Finset.range n, δ i
  have xs (n) : x (n+1) = x n + δ n := Finset.sum_range_succ ..
  have hx (n) : y (n+N) = f (x n) + y N := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [xs, f.app_add, hδ', Nat.succ_add, ih]; abel
  obtain ⟨z,hz⟩ := B.complete.exists_hasLim x (fun n => r (n+N)) (fun n => hr _)
    ((summable_nat_add_iff N).mpr hs) (fun n => by simpa [xs] using hδ n)
  suffices H : C.HasLim y (f z + y N) from ⟨_, H.bounds hr hs hy⟩
  intro t ht
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hd ht)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hz u hu)
  filter_upwards [eventually_ge_atTop (m+N)] with n hn
  have HH := hx (n-N)
  rw [Nat.sub_add_cancel (by omega)] at HH
  apply C.mono_mem (lt_min_iff.mp hu').2.le
  rw [h _ (lt_min_iff.mp hu').1, HH, add_sub_add_right_eq_sub, ← f.app_sub]
  exact Part.mem_image f (hm _ (by omega))

lemma Gauge.isLC_of_bounded {B : Gauge X} (hb : ∀ s, 0 < s → h ⊤ (B.ball s) ≠ ⊤) :
    B.IsLC := by
  intro s hs ε hε
  filter_upwards [eventually_ge_atTop ((h ⊤ (B.ball s)).toReal / ε)] with t ht
  exact (h_mono le_top le_rfl).trans ((ENNReal.le_ofReal_iff_toReal_le (hb s hs)
    (ENNReal.toReal_nonneg.trans ((div_le_iff₀' hε).mp ht))).mpr ((div_le_iff₀' hε).mp ht))

variable [P.Saturated]

private lemma capped (hX : LCCompact X) {d : ℝ} (hd : 0 < d) :
    ∃ B : Gauge X, B.ball d = ⊤ ∧ ∀ r, 0 < r → h ⊤ (B.ball r) ≠ ⊤ := by
  obtain ⟨B,hB⟩ := hX.lc
  let C : Balls X := {
    ball r := if r < d then B.ball r else ⊤
    ball_nonpos hr := by rw [_root_.ite_eq_left (hr.trans_lt hd), B.ball_nonpos hr]
    neg_ball r := by split_ifs <;> simp
    add_ball {r s} hr hs := by
      split_ifs <;> first | exact le_top | exact B.add_ball hr hs | exfalso; linarith
    sep := by
      apply bot_unique
      refine le_trans ?_ B.sep.le
      refine le_iInf₂ fun r hr => ?_
      obtain ⟨u,hu,h⟩ := exists_between (lt_min hd hr)
      refine iInf₂_le_of_le u hu ?_
      rw [_root_.ite_eq_left (lt_min_iff.mp h).1]
      exact B.ball_mono (lt_min_iff.mp h).2.le
    exhaust := top_unique (le_iSup_of_le d (by simp)) }
  have hc : C.Complete := C.complete_of_small B (𝟙 X) hd (by intro r hr; simp [C,hr])
  refine ⟨⟨C,hc⟩, by simp [C], fun r hr => ?_⟩
  change h ⊤ (if r < d then B.ball r else ⊤) ≠ ⊤
  split_ifs
  · exact hX.h_ne_top (hB.finiteVol hr).1 _
  · simp

namespace LCCompact

universe v
variable [UnivLE.{v,u}] {ι : Type v} [Countable ι] {F : ι → P.RAb}

private lemma pi_gauge (hF : ∀ i, LCCompact (F i)) :
    ∃ B : Gauge (∏ᶜ F), (∀ r, 0 < r → h ⊤ (B.ball r) ≠ ⊤) ∧
      ∀ r, 0 < r → ∃ s : Finset ι, ∀ ⦃U⦄ (x : (∏ᶜ F) U),
        (∀ i ∈ s, Pi.π F i x = 0) → B.ball r x := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  let d (i : ι) : ℝ := 1 / (e i + 1 : ℝ)
  have hd i : d i ≤ 1 := div_le_self (by norm_num) (by simp)
  have td : Tendsto d cofinite (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (by simpa [Nat.cofinite_eq_atTop] using he.tendsto_cofinite)
  choose G hG hG' using fun i => capped (hF i) (d := d i) (by unfold d; positivity)
  let g := fun i => (G i).toBalls
  have top i {r} (hr : d i ≤ r) : (g i).ball r = ⊤ :=
    top_unique ((hG i).ge.trans ((G i).ball_mono hr))
  let p := Pi.π F
  have hs : Joint.separates p := fun _ _ _ h => limit_ext fun i => h i.as
  have he : Joint.exhaustive p g := by
    intro U x
    apply Loc.pure
    exact fun _ => ⟨1,fun i => by rw [top i (hd i)]; trivial⟩
  have hc : Joint.closed p g := by
    intro U y _
    obtain ⟨x,hx⟩ := limit_exists (F := Discrete.functor F) (fun i => y i.as)
      (by rintro ⟨_⟩ ⟨_⟩ ⟨⟨⟨⟩⟩⟩; simp)
    exact ⟨x, fun i => hx ⟨i⟩⟩
  let B := Joint.gauge p G hs he hc
  have fin {r : ℝ} (hr : 0 < r) : {i | d i ≤ r}ᶜ.Finite := td.eventually (ge_mem_nhds hr)
  refine ⟨B, fun r hr => ?_, fun r hr => ?_⟩
  · have eq : B.ball r = ⨅ i, ((g i).ball r).preimage (p i) := by
      ext; rw [Part.iInf_apply]; rfl
    rw [eq]
    apply ne_top_of_le_ne_top _ (h_iInf_le ..)
    rw [tsum_eq_sum (s := (fin hr).toFinset), ENNReal.sum_ne_top]
    · intro i _
      rw [← h_image]
      exact ne_top_of_le_ne_top (hG' i r hr) (h_mono le_top le_rfl)
    · intro i hi
      have : d i ≤ r := by simpa using hi
      simp [top i this]
  · refine ⟨(fin hr).toFinset, fun U x hx i => ?_⟩
    change (g i).ball r (Pi.π F i x)
    by_cases hi : d i ≤ r
    · rw [top i hi]; trivial
    · rw [hx i (by simpa using hi)]; exact Part.zero _

lemma pi (hF : ∀ i, LCCompact (F i)) : LCCompact (∏ᶜ F) := by
  obtain ⟨B,h,_⟩ := pi_gauge hF
  exact ⟨B,Gauge.isLC_of_bounded h,h _ one_pos⟩

omit [UnivLE.{v,u}]
variable {D : ℕᵒᵖ ⥤ P.RAb}

lemma limit (hD : ∀ n, LCCompact (D.obj (op n))) : LCCompact (limit D) := by
  have h : LCCompact (Tower.prod D) := pi (F := fun i => D.obj (op i)) hD
  let S := ShortComplex.mk _ _ (Tower.inc_delta D)
  have : Mono S.f := inferInstanceAs (Mono (Tower.inc D))
  exact (h.kernel h.lc S.g).iso ((kernelIsKernel _).conePointUniqueUpToIso
    (show S.Exact from Tower.exact_inc_delta _).fIsKernel)

private def backward (D : ℕᵒᵖ ⥤ P.RAb) (N n : ℕ) : Tower.prod D ⟶ D.obj (op n) :=
  if _ : n < N then Tower.π D n + backward D N (n+1) ≫ Tower.step D n else 0
termination_by N-n

omit [P.Saturated] in
private lemma solve (D : ℕᵒᵖ ⥤ P.RAb) (s : Finset ℕ) :
    ∃ f : Tower.prod D ⟶ Tower.prod D,
      ∀ n ∈ s, f ≫ Tower.delta D ≫ Tower.π D n = Tower.π D n := by
  let N := s.sup id + 1
  refine ⟨Pi.lift (backward D N), fun n hn => ?_⟩
  have : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  rw [Tower.delta_π, Preadditive.comp_sub]
  simp only [Tower.π, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
  rw [backward, _root_.dite_eq_left this, add_sub_cancel_right]

lemma acyclic (hD : ∀ n, LCCompact (D.obj (op n))) : Tower.Acyclic D := by
  obtain ⟨B, hb, hb'⟩ := pi_gauge (F := fun i => D.obj (op i)) hD
  have hB : B.IsLC := Gauge.isLC_of_bounded hb
  have h : LCCompact (Tower.prod D) := ⟨B,hB,hb _ one_pos⟩
  let δ := Tower.delta D
  have c : B.Closed (Part.image ⊤ δ) := by
    rw [← Subobject.part_image]
    exact (hB.isClosed_iff _).mpr (h.closed_image h.lc δ)
  apply (RAb.epi_iff δ).mpr
  intro U y
  suffices hh : Part.image ⊤ δ y by simpa [Part.image_apply] using hh
  apply c
  simp only [Balls.cl, Part.iInf_apply]
  intro r hr
  obtain ⟨s,hs⟩ := hb' r hr
  obtain ⟨f,hf⟩ := solve D s
  have step : B.ball r (y - δ (f y)) := by
    refine hs _ (fun n hn => ?_)
    change Tower.π D n (y - Tower.delta D (f y)) = 0
    rw [PreAb.Hom.app_sub, ← RAb.comp_apply, ← RAb.comp_apply, hf n hn, sub_self]
  simpa using Part.mem_add (Part.mem_image δ (Part.top_apply (f y))) step

end LCCompact

variable {D E : ℕᵒᵖ ⥤ P.RAb}

lemma LCCompact.epi_limMap (hD : ∀ n, LCCompact (D.obj (op n)))
    (hE : ∀ n, LC (E.obj (op n))) (f : D ⟶ E)
    (hf : ∀ n, Epi (f.app (op n))) : Epi (limMap f) := by
  let S := ShortComplex.mk _ _ (kernel.condition f)
  have hS : S.ShortExact :=
    { exact := S.exact_of_f_is_kernel (kernelIsKernel _)
      mono_f := inferInstanceAs (Mono (kernel.ι f))
      epi_g := by
        have : ∀ n, Epi (f.app n) := fun n => hf n.unop
        exact NatTrans.epi_of_epi_app f }
  suffices hc : Tower.Acyclic S.X₁ from (Tower.shortExact_lim hS hc).epi_g
  apply LCCompact.acyclic
  intro n
  have h := hS.map_of_exact ((evaluation _ _).obj (op n))
  have := h.mono_f
  exact ((hD n).kernel (hE n) (f.app (op n))).iso ((kernelIsKernel _).conePointUniqueUpToIso
    h.exact.fIsKernel)

lemma LCCompact.epi_limit (hX : LCCompact X)
    (hD : ∀ n, LC (D.obj (op n))) (f : X ⟶ Limits.limit D)
    (hf : ∀ n, Epi (f ≫ limit.π D (op n))) : Epi f := by
  let s := (limit.cone D).extend f
  have := epi_limMap (fun _ => hX) hD s.π hf
  have : limit.π _ (op 0) ≫ f = limMap s.π := by
    apply limit.hom_ext
    intro n
    rw [limMap_π, ← limit.w _ (homOfLE (Nat.zero_le n.unop)).op]
    simp [s]
  exact epi_of_epi_fac this

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
