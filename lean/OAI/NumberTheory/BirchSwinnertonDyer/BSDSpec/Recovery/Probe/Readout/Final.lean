module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Contour

/-!
Forecast packaging.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open FP Polynomial

variable {α : Type} [Code α]

private lemma f_list {d : α → ℕ} {g : α → ℕ → ℂ} (hd : F d)
    (hg : FC (fun x : α × ℕ => g x.1 x.2)) :
    ∃ p : α → List Gauss, F p ∧ (∀ x, (p x).length = d x) ∧
      ∀ x, listPoly (p x) = pack (d x) (g x) := by
  obtain ⟨k,hk,e⟩ := hg
  let p x := (List.range (d x)).map (fun j => k (x,j))
  have len (x) : (p x).length = d x := by simp [p]
  refine ⟨p,by unfold p; fun_prop,len,fun x => ?_⟩
  rw [listPoly, len, pack]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.getElem?_eq_getElem (by rw [len]; exact Finset.mem_range.mp hj)]
  simp [p, e]

private structure Encodes (z : ℤ) (vol : ℚ) (c : Gauss) (r : ℚ)
    (b d : ℕ) (ν ψ : ℕ → ℂ) (x : Forecast) : Prop where
  rank : x.rank = z
  volume : x.volume = vol
  center : x.center = c
  radius : x.radius = r
  len : x.poles.length = d
  bot : x.poly = botPoly d ν
  top : listPoly x.residues = topPoly d ν
  clear : listPoly x.remainder = pack (span b) ψ

private lemma package {z : α → ℤ} {vol : α → ℚ} {c : α → Gauss} {r : α → ℚ}
    {b d : α → ℕ} {ν ψ : α → ℕ → ℂ}
    (hz : F z) (hv : F vol) (hc : F c) (hr : F r) (hb : F b) (hd : F d)
    (hn : FC (fun x : α × ℕ => ν x.1 x.2)) (hp : FC (fun x : α × ℕ => ψ x.1 x.2)) :
    ∃ g : α → Forecast, F g ∧ ∀ x,
      Encodes (z x) (vol x) (c x) (r x) (b x) (d x) (ν x) (ψ x) (g x) := by
  obtain ⟨q,fq,len,eq⟩ := f_list (g := fun x => den (d x) (ν x)) hd (by fun_prop)
  obtain ⟨p,fp,_,ep⟩ := f_list (g := fun x => num (d x) (ν x)) hd (by fun_prop)
  obtain ⟨v,fv,_,ev⟩ := f_list (f_span hb) hp
  refine ⟨fun x => Forecast.codec.symm (z x, vol x, c x, r x, q x, p x, v x),
    (F.uncopy Forecast.codec).comp (by fun_prop),
    fun x => ⟨rfl,rfl,rfl,rfl,len x,?_,ep x,ev x⟩⟩
  change listPoly (q x) + X ^ (q x).length = _
  rw [len, eq, botPoly_sum]

theorem scan : ScanResult := by
  intro α _ a ha D
  obtain ⟨log,norm,centerAlg⟩ := center
  obtain ⟨z,v,fz,fv,hv⟩ := centerAlg a ha
  obtain ⟨k,fk,R⟩ := recorder a ha
  obtain ⟨S⟩ := ship_exists D
  have hc := S.fc
  have hr := S.fr
  let vol t := (v (t,0)).re
  let ν t := echo k t (S.c t.1) (S.r t.1)
  let ψ t := clear k t (S.c t.1) (S.r t.1)
  have fn : FC (fun x : (ℕ × α) × ℕ => ν x.1 x.2) := by unfold ν; fun_prop
  have fb : F (fun x : ℕ × α => x.1) := by fun_prop
  obtain ⟨g,fg,out⟩ := package (vol := vol) (ψ := ψ) (b := Prod.fst)
    fz (by unfold vol; fun_prop)
    (hc.comp fb) (hr.comp fb) fb (f_count fb fn) fn (by unfold ψ; fun_prop)
  refine ⟨g,fg,fun T θ h hp good => ⟨1/2,by norm_num,?_⟩⟩
  obtain ⟨p⟩ := indexable T D
  obtain ⟨f,hf,C,hC,sweep⟩ := S.sweep p
  have rel := R T C θ h hp (good C hC)
  have sig : Signal (masses p) (S.sites p) (fun b => ν (b, θ b)) h := by
    refine ⟨hp,masses_ne p,S.track p,?_⟩
    filter_upwards [rel,sweep,S.encloses] with b h1 h2 h3 n hn
    have r0 : (S.r b:ℂ) ≠ 0 := by exact_mod_cast h3.1.ne'
    simpa only [ν, Hankel.seq, mul_div_cancel₀ _ r0] using (h1 h2).2 n hn
  obtain ⟨ρ,d,hρ,e⟩ := hv T C θ h hC hp (good C hC)
  filter_upwards [e,rel,sweep,S.encloses,sig.count,sig.residues,
    loss_final hp d,loss_final hp 10,loss_final hp 11,loss_final hp 13]
    with b h0 h1 h2 h3 count res lv la lm lw
  obtain ⟨w,inj,poles⟩ := res
  specialize out (b, θ b)
  dsimp only at out count
  rw [count] at out
  have frame u : (g (b, θ b)).frame u = S.chart b u := by
    rw [Forecast.frame, out.center, out.radius]; rfl
  refine ⟨out.rank.trans h0.1,?_,out.len,?_,?_,?_⟩
  · have here := h0.2 0 (by simpa using hρ.le)
    rw [map_zero, (norm T).2.1, T.spectrum.center.2] at here
    rw [out.volume]
    refine le_trans ?_ lv
    simpa [vol, loss] using (Complex.abs_re_le_norm _).trans here
  · rw [out.radius]; exact_mod_cast h3.1
  · refine ⟨w ∘ p.symm,inj.comp p.symm.injective,?_⟩
    intro x
    obtain ⟨i,rfl⟩ := p.surjective x
    rw [Function.comp_apply, p.symm_apply_apply, frame, Forecast.res, out.bot, out.top]
    refine ⟨(poles i).1,?_,(poles i).2.2.trans lm⟩
    have r0 : (S.r b:ℂ) ≠ 0 := by exact_mod_cast h3.1.ne'
    have rad : ‖(S.r b:ℂ)‖ ≤ (b:ℝ) := by
      simpa [abs_of_pos h3.1] using h3.2.1
    have eq : S.chart b (w i) - p i = S.r b * (w i - S.sites p b i) := by
      rw [Ship.chart, Ship.sites, mul_sub, mul_div_cancel₀ _ r0]
      ring
    rw [eq, norm_mul]
    exact (mul_le_mul_of_nonneg_left (poles i).2.1 (norm_nonneg _)).trans ((loss_step rad).trans lw)
  · refine ⟨f,hf,fun z => ?_⟩
    rw [frame, out.clear, eval_pack]
    exact fun hz => ((h1 h2).1 _ (h3.2.2 z hz)).trans la

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout
