module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelSampling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling

-- internal

/-!
# Fourier bounds for packets

Analysis (`hear`) of a sealed profile. Synthesis over the whole lattice
recovers this profile on tile modulo dust by Sampling. For packed profiles
we can synthesize just the band, by the narrow-band condition and spectral
decay. We also show stability of `Packed`, `Roll` under spatial derivatives,
and an automatic narrow-band criterion in the ribbon case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology
open scoped Est

open Ep (K H)

variable [Epoch] [Ladder]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : ℋ Parcel} {A c t : ℋ ℝ}
  {f : ℋ (X 3 → E)} {g : ℋ (X 4 → E)}
  {x : ℋ (X 3)} {k : ℋ Net.Key}

open Gauge Net Parcel
open PO -- internal

/-! ## Band, estimates, and synthesis -/

omit [Ladder] in
theorem Parcel.band_bounds (hb : Ev (k ∈ p.band)) :
    Ev (k ∈ keys) ∧ Ev (|-eta k 0 / p.tone - 1| ≤ 0.05) ∧ Ev (‖eta k‖ ≤ H.val ^ 6) := /-impl-/ by
  simpa only [band, Finset.mem_filter, Ev.and_iff] using hb

theorem Shape.band_size (_hp : Shape p) :
    K.g.Dom (fun [_] => (p.band.card : ℝ)) ((Net.rad * H.val ^ 6)^3) := /-impl-/ by
  refine count_keys (by dust [rad_mag]) (fun k hk i => ?_)
  have h : Ev (|(k i : ℝ)| / rad ≤ H.val ^ 6) := by
    evt [(band_bounds hk).2.2] with hk'
    rw [← abs_of_pos rad_pos, ← abs_div]
    exact (norm_le_pi_norm (eta k) i).trans hk'
  dust [h, rad_mag, show Ev (0 < rad) from Ev.all rad_pos]

theorem Shape.band_mem (hp : Shape p) (ht : Tuned p (eta k 0))
    (hf : K.g.Dom (eta k) p.tone) : Ev (k ∈ p.band) := /-impl-/ by
  simp only [band, Finset.mem_filter, Ev.and_iff]
  refine ⟨key_of_eta (by dust [hf, hp.tone_hi]), ?_, ?_⟩
  · evt [ht 100] with h
    exact h.trans (by norm_num)
  · dust [hf, hp.tone_hi]

theorem Packed.hear_tuned (hf : Packed p f A) (hp : Shape p)
    (hk : Ev (k ∈ Net.keys)) (hn : ¬ Dust (p.hear f k) A) :
    Tuned p (Net.eta k 0) ∧ K.g.Dom (Net.eta k) p.tone ∧ Ev (k ∈ p.band) := /-impl-/ by
  have ht := not_not.mp (mt (hf.narrow k hk) hn)
  have hd := hf.envelope.hear_freq hp hk hn
  exact ⟨ht, hd, hp.band_mem ht hd⟩

/-- Synthesize on tile; recover the sealed profile. -/
theorem Packed.play_tile (hf : Packed p f A) (hp : Shape p)
    (hx : Ev (x ∈ Net.tile)) :
    Dust ((∑ k ∈ p.band, Net.plane k x • p.hear f k) - p.sealAt f x) A := /-impl-/ by
  refine (Dust.symm (dust_subset keys_modt ?_ ?_)).trans (hf.envelope.sample hp |>.rec_val hx)
  · evt []; exact Finset.filter_subset _ _
  · intro k hk hm
    have he : Dust (p.hear f k) A := by
      by_contra hn
      exact hm (hf.hear_tuned hp hk hn).2.2
    dust [he, dom_plane k x]

/-- Synthesize on box; recover the original profile. -/
theorem Packed.play (hf : Packed p f A) (hp : Shape p)
    (hx : Ev (x ∈ p.box)) :
    Dust ((∑ k ∈ p.band, Net.plane k x • p.hear f k) - f x) A := /-impl-/
  (hf.play_tile hp (by evt [hx, hp.box_tile] with hx h; exact h hx)).trans (hf.dust_seal hp hx)

theorem Shape.hear_bound (hp : Shape p)
    (hf : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → K.g.Dom (f y) A)
    (k : ℋ Net.Key) :
    K.g.Dom (p.hear f k) (A / Net.rad ^ 3) := /-impl-/ by
  classical
  let S : ℋ (Finset Key) := keys.filter fun j => loc j ∈ p.box
  have hb (j : ℋ Key) (hj : Ev (j ∈ S)) : Ev (loc j ∈ p.box) := by
    evt [hj]; exact (Finset.mem_filter.mp hj).2
  have hs : K.g.Dom (S.card : ℋ ℝ) (mesh⁻¹ ^ 3) := by
    refine count_keys (by dust [mesh_mag]) (fun j hj i => ?_)
    have he : Ev (‖mesh * (j i : ℝ)‖ ≤ ‖loc j‖) := by
      evt []; rw [← step_eq]; exact norm_le_pi_norm (loc j) i
    dust [hp.box_size (hb _ hj), mesh_mag, he]
  let v : ℋ (Key → E) := fun j => plane (-k) (loc j) • p.sealAt f (loc j)
  have hd : K.g.Dom (∑ j ∈ S, v j) (S.card * A) :=
    Dom.hsum_card (fun j hj =>
      ((dom_plane _ _).smul ((hp.cut _).val.smul (hf _ (hb _ hj)))).trans (by dust []))
  have he : Ev ((∑ j ∈ S, v j) = ∑ j ∈ keys, v j) := by
    evt [hp.cage_box, hp.cut_off] with h1 h2
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj hn => ?_)
    have hh : loc j ∉ p.cage :=
      fun h => hn (Finset.mem_filter.mpr ⟨hj, interior_subset (h1 h)⟩)
    simp only [v, sealAt, (h2 _ hh).eq_of_nhds, Pi.zero_apply, zero_smul, smul_zero]
  exact (Dom.refl.smul (hd.congr he)).trans (by dust [hs, mesh_mag, keys_mag, rad_mag])

theorem Shape.sum_hear (hp : Shape p)
    (hf : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → K.g.Dom (f y) A) :
    K.g.Dom (∑ k ∈ p.band, ‖p.hear f k‖) (A * H.val ^ 18) := /-impl-/ by
  refine (Dom.hsum_card (fun k _ => (hp.hear_bound hf k).norm)).trans ?_
  dust [hp.band_size, rad_mag]

/-- Individual coefficient bound: the grid sample fraction in the box is ≲ 1/rad³. -/
theorem Packed.hear_bound (hf : Packed p f A) (hp : Shape p) (k : ℋ Net.Key) :
    K.g.Dom (p.hear f k) (A / Net.rad ^ 3) := /-impl-/
  hp.hear_bound (fun _ => hf.val) k

/-- ℓ¹ bound paying for the bandwidth. -/
theorem Packed.sum_hear (hf : Packed p f A) (hp : Shape p) :
    K.g.Dom (∑ k ∈ p.band, ‖p.hear f k‖) (A * H.val ^ 18) := /-impl-/
  hp.sum_hear (fun _ => hf.val)

/-! ## Derivatives -/

-- begin internal

private theorem seal_pd (hf : Packed p f A) (hp : Shape p) (i : Fin 3) (x : ℋ (X 3)) :
    Dust (p.sealAt (pd i f) x - pd i (p.sealAt f) x) A := by
  by_cases hx : Ev (x ∈ p.box)
  · by_cases ht : Heart p x
    · refine Dust.of_eq ?_
      evt [ht.cut hp] with he
      have hef : p.sealAt f =ᶠ[𝓝 x] f := by
        filter_upwards [he] with y hy; rw [sealAt, hy, one_smul]
      rw [sealAt, he.eq_of_nhds, one_smul, pd_congr _ hef]
    · have hd : Dust (-(pd i p.cut x • f x)) A := by
        dust +defeq [((hp.cut x).pd (l := ⊤) i le_top).val, hp.cap i, hp.tone_hi, hf.tail x hx ht]
      refine hd.congr ?_
      evt [(hf.sym hp hx).uc.diff le_top, (hp.cut x).uc.diff le_top] with hf hc
      unfold sealAt
      rw [pd_smul i hc hf]
      abel
  · refine Dust.of_eq ?_
    evt [hp.seal_off (f := f) hx, hp.seal_off (f := pd i f) hx] with h1 h2
    rw [h2.eq_of_nhds, pd_congr _ h1]
    exact (pd_const (x := x) i (0 : E)).symm

-- end internal

/-- Asymptotic Fourier differentiation law. -/
theorem Packed.hear_pd (hf : Packed p f A) (hp : Shape p) (i : Fin 3)
    (hk : Ev (k ∈ Net.keys)) :
    Dust (p.hear (pd i f) k - (Complex.I * (Net.eta k i : ℂ)) • p.hear f k) A := /-impl-/ by
  refine (dust_ft_sub (fun j _ => seal_pd hf hp i (loc j)) k).trans ?_
  have h := (hf.envelope.sample hp).ft_rep i 1 hk
  simp only [List.replicate_one, pds_cons, pds_nil, pow_one] at h
  exact h

-- begin internal

private theorem env_pd (hf : Packed p f A) (hp : Shape p) (i : Fin 3) (hx : Ev (x ∈ p.box)) :
    K.g.Sym ⊤ (p.peel (pd i f)) x p.caps (A * p.tone) := by
  have he := hf.env x hx
  refine (((((hp.grad x i).clm imagL).smul he).mono (by dust [])).add
    ((he.pd i le_top).mono (by dust [hp.cap i]))).congr ?_
  evt [(hp.phase x) 1 le_top, he.uc 1 le_top] with hp he
  filter_upwards [hp.ev_nat, he.ev_nat] with y hp he
  have hid : pd i f y = pd i (fun z => cis (p.phase z) • p.peel f z) y := by
    simp only [peel, smul_smul, cis_cancel, one_smul]
  have hc : CAt 1 (fun z => cis (p.phase z)) y := by unfold cis; est
  rw [peel, hid, pd_smul i hc.diff1 he.diff1, pd_cis hp.diff1, smul_add]
  rw [mul_smul, smul_smul, smul_smul (cis (-p.phase y)), mul_comm (cis (-p.phase y)),
    cis_cancel, one_smul, one_smul]
  rfl

private theorem tail_pd (hf : Packed p f A) (hp : Shape p) (i : Fin 3)
    (hx : Ev (x ∈ p.box)) (ht : ¬ Heart p x) :
    Dust (pd i f x) (A * p.tone) := by
  have hs : Ready p.box (fun _ => p.tone) :=
    Ready.cube (by evt [hp.wide_pos] with hw; positivity)
      (fun _ => by dust [hp.tone_lo, hp.wide_mag])
  intro r
  let b : ℝ := max 1 (-r)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨a, ha, hs⟩ := hs x hx i b hb
  have hy : Ev (x + a • axis (X 3) i ∈ p.box) := by
    simpa only [one_smul] using hs 1 (Ev.all (by simp))
  have ht' : ¬ Heart p (x + a • axis (X 3) i) := by
    intro ht'
    apply ht
    refine ht'.move_small hp ?_
    simp only [sub_add_cancel_left, norm_neg, norm_smul, axis_norm]
    dust [ha, hb]
  have hd := quot_pd (x := x) (a := a) i (by dust [ha])
    (fun s h => hf.sym hp (hs s h))
  dust [ha, hf.tail _ hy ht', hf.tail _ hx ht, hd, show -b ≤ r from neg_le.mp (le_max_right ..)]

-- end internal

/-- Spatial differentiation preserves packed profiles with amplitude cost tone.

* After peeling, by Leibniz and phase gradient bounds.
* Tails: difference quotients (`Heart` invariant under small shifts).
* Narrow frequency support by Fourier differentiation. -/
theorem Packed.spatial (hf : Packed p f A) (hp : Shape p) (i : Fin 3) :
    Packed p (pd i f) (A * p.tone) := /-impl-/ by
  refine ⟨fun _ => env_pd hf hp i, fun _ => tail_pd hf hp i, fun k hk ht => ?_⟩
  dust [hf.hear_pd hp i hk, hf.narrow _ hk ht, eta_coord_bound hk i, hp.tone_lo]

theorem Roll.spatial (hg : Roll p g t c A) (hp : Shape p) (i : Fin 3) :
    Roll p (pd i.succ g) t c (A * p.tone) := /-impl-/ by
  refine ⟨fun x hx => (hg.loc x hx).pd _ le_top, fun j =>
    (((hg.tower j).spatial hp i).mono (by dust [])).local_congr hp (fun x hx => ?_)⟩
  let w := List.replicate j (0 : Fin 4)
  evt [hg.loc x hx (w.length+1) le_top] with h
  filter_upwards [(near_space t x).eventually h.ev_nat] with y h
  rw [pd_slice i (h.pds w (by simp [add_comm]))]
  have hh : (w ++ [i.succ]).Perm (i.succ :: w) := by simp
  simpa only [pds_append, pds_cons, pds_nil] using
    (pds_perm (x := X.cons t y) (f := g) hh (by simpa using h))

/-! ## Ribbon criterion

Translate frequency by an exact lattice frequency centering the phase,
to read the axial localization by spectral decay. -/

-- begin internal

private theorem center (hf : Envelope p f A) (hp : Shape p)
    (q : ℋ Key) (hq : ∀ i, K.g.Dom (eta q i) p.tone)
    (d : ℋ (X 3)) (hd : ∀ i, K.g.Dom (p.caps i) (d i))
    (h : ∀ i, ∀ x : ℋ (X 3), Ev (x ∈ p.box) → K.g.Dom (pd i p.phase x + eta q i) (d i))
    (x : ℋ (X 3)) :
    K.g.Sym ⊤ (fun y => plane q y • p.sealAt f y) x d A := by
  by_cases hx : Ev (x ∈ p.box)
  · have hs : Ready p.box p.caps := Ready.cube
      (by evt [hp.wide_pos] with hw; positivity)
      (fun i => by dust [hp.caps_lo i, hp.wide_mag])
    let L : ℋ (X 3 →L[ℝ] ℝ) := dotCLM _ (eta q)
    have he : K.g.Drift ⊤ (fun y => p.phase y + L y) x d 1 := by
      refine drift_grad ((hp.phase x).add (fun n _ => Ev.all L.contDiff.contDiffAt)) (fun i => ?_)
      have hr : K.g.Sym ⊤ (fun y => pd i p.phase y + eta q i) x p.caps (d i) :=
        hs.renew ⟨1, fun y _ =>
          ((hp.grad y i).add (Sym.const (hq i))).mono
            (by dust [hd i, hp.caps_lo i, hp.tone_hi])⟩ (h i) hx
      refine (hr.cost hd).congr ?_
      evt [hp.phase x 1 le_top] with hu
      filter_upwards [hu.ev_nat] with y hy
      rw [pd_add i hy.diff1 L.differentiableAt]
      have : pd i L y = eta q i := by rw [pd, L.fderiv]; exact dot_axis _ _
      rw [this]
    refine (((sym_cis he).smul ((hf.seal_env hp x).cost hd)).mono (by dust [])).congr ?_
    evt []
    filter_upwards with y
    rw [peel, add_comm (p.phase y), cis_add, smul_smul, mul_assoc, cis_cancel, mul_one]
    rfl
  · refine Sym.zero.congr ?_
    evt [hp.seal_off (f := f) hx] with he
    filter_upwards [he] with y hy
    rw [hy, Pi.zero_apply, smul_zero]

-- end internal

/-- Automatic narrowness if the axial phase gradient is well approximated by −tone.
Center it by adding a lattice frequency. This brings the axial derivative cap well
below the tone: use interpolation for the new phase gradient (`center`). Then
spectral decay yields narrowness upon shifting back. -/
theorem packed_of_ribbon
    (hp : Shape p) (hr : Ev (p.ribbon = true))
    {δ : ℝ} (hδ : 0 < δ)
    (grad : ∀ y : ℋ (X 3), Ev (y ∈ p.box) →
      K.g.Dom (pd 0 p.phase y + p.tone) (p.tone * K.val ^ (-δ)))
    (env : ∀ y : ℋ (X 3), Ev (y ∈ p.box) →
      K.g.Sym ⊤ (p.peel f) y p.caps A)
    (tail : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → ¬ Heart p y → Dust (f y) A) :
    Packed p f A := /-impl-/ by
  have hf : Envelope p f A := ⟨env, tail⟩
  obtain ⟨q, hq, hqt⟩ := axial_eta p.tone
  have hd (i : Fin 3) : K.g.Dom (eta q i) p.tone := by
    cases i using Fin.cases with
    | zero => dust +defeq [hq, hp.tone_lo, rad_mag]
    | succ i =>
      refine Dom.zero.congr ?_
      evt [hqt]; exact congrFun hqt.symm i
  let a : ℋ ℝ := max |p.caps 0| (|p.tone| * K.val ^ (-δ))
  have ha : K.g.Dom (p.caps 0) a := by dust +zeta []
  have ha' : ¬ K.g.Dom p.tone a := by
    dust +zeta [hp.rib hr, caps_z hr, hδ]
  let d : ℋ (X 3) := X.cons a (fun _ => p.tone)
  have hs (x : ℋ (X 3)) : K.g.Sym ⊤ (fun y => plane q y • p.sealAt f y) x d A := by
    refine center hf hp q hd d (fun i => ?_) (fun i y hy => ?_) x
    · cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact hp.cap _
    · cases i using Fin.cases with
      | zero =>
        change K.g.Dom _ a
        have hq' := hq.trans (show K.g.Dom rad⁻¹ a by dust [ha, hp.caps_lo 0, rad_mag])
        refine (((grad y hy).trans ?_).add hq').congr ?_
        · dust +zeta []
        · evt []; abel
      | succ i =>
        exact (hp.grad y _).val.add (hd _)
  refine hf.packed (fun k hk ht => ?_)
  by_contra hn
  apply ht
  have hm : Ev (k+q ∈ keys) := by
    apply key_of_eta
    simp only [eta_add]
    dust [Dom.pi hd, hf.hear_freq hp hk hn, hp.tone_hi]
  have h0 : K.g.Dom (eta (k+q) 0) a := by
    by_contra he
    apply hn
    refine (ft_decay (i := 0) hs ?_ hm he).congr ?_
    · intro x hx
      evt [hp.focus f 0 x hx] with hz
      rw [hz, smul_zero]
    · evt []; rw [ft_plane, add_sub_cancel_right, hear]
  have href : Tuned p (-p.tone) := by
    intro n
    evt [hp.pos] with hp
    rw [neg_neg, div_self hp.ne', sub_self, abs_zero]
    positivity
  refine href.move ?_
  have he : Ev (eta k 0 - -p.tone = eta (k+q) 0 - (eta q 0 - p.tone)) := by
    evt []; rw [eta_add, Pi.add_apply]; abel
  dust [he, hq, hp.tone_lo, h0, ha', rad_mag]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
