module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Seeds.Rise
import OAI.NumberTheory.HeckeWeil.Information.Info

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open OAI.NumberTheory.HeckeWeil.Information OAI.NumberTheory.ShaFiniteness Sheet Real

variable {W : Coh} [W.Metric] {G : Type} [AddCommGroup G] {D : ℕ}
  {σ : Type} {p : Polar W G D σ} {q : Param}
  {K : W.Book} {α α' : Type}

namespace Seed
open NFlag

variable (u : K.Enc G)

private def pad : Pad W G := ⟨K,u,1⟩

omit [AddCommGroup G] in
private lemma sep : (pad u).sep = u.box := mul_one _

private lemma shift [BackAPI] (e : K.Enc α) (f : α → G) :
    (pad u).shift e f = W.Harr ((e.prod u).arrow (e.prod u) (Pad.shear f)) := by
  simp [Pad.shift, Pad.move, pad, Ob.back_one]
  rw [Ob.id_one, mul_one]

variable [BackAPI] [Coh.Book.Enc.Laws K] (s : Seed p q)

variable [Fintype G]

private lemma bright (v : σ) {J : ℝ} (hJ : J ≤ q.t) (ready : p.Ready J)
    {j} (h : N q j = D) :
    (pad u).Bright q p (s.profile u id) 1e-18 := by
  let l := Grid.top (p.c v).kill_self
  have hd : H q ∣ D := by rw [← h]; exact (H_dvd_B q).trans (B_dvd_N q j)
  have hu : s.Usable (id : G → G) := s.usable_grid l dvd_rfl hd
  refine ⟨⟨?_, K.unit.register⟩, ?_, ?_⟩
  · rw [sep]
    exact s.good_profile u hu
  · let b := K.encode (digit_binary q)
    obtain ⟨t,_,ht⟩ := s.rise l (b.prod u) v hJ ready dvd_rfl h
    refine ⟨b,t,?_⟩
    unfold Pad.movement
    rw [sep]
    change 1e-18 ≤ ((s.image u id).ll (W.H b.box)).d₁
      (((pad u).shift b (kick q t)).act ((s.image u id).ll (W.H b.box)))
    have hdig : s.Usable ((id : G → G) ∘ (Prod.snd (α := Digit q))) :=
      s.usable_digit l dvd_rfl hd
    rw [shift, s.ll_image u b hu, s.act_image _ _ hdig]
    exact le_trans ((by norm_num : (1e-18 : ℝ) ≤ 1e-17).trans
      (le_add_of_nonneg_right (by positivity))) ht
  · intro d hd' a ha α e z hz
    change K.Enc α at e
    have := e.finite
    have := e.nonempty
    have eq : (pad u).aimed (s.profile u id) e z =
        fun g => s.profile (e.prod u) (wave l z g) := by
      funext g w
      unfold Pad.aimed
      have hu' : s.Usable ((id : G → G) ∘ (Prod.snd (α := α))) :=
        fun i => (hu i).comp (uniform_snd _ _)
      rw [shift, s.ll_profile u e hu, s.act_profile _ _ hu']
      rfl
    rw [sep, eq]
    exact s.glow l dvd_rfl hd z (e.prod u) hd' ha hz Set.univ
      (fun g _ i => by rw [mul_smul, (p.c v).kill_self, smul_zero])

omit [BackAPI] in
private lemma four_bound {γ : Type} [AddCommGroup γ] (q : Param) (e : K.Enc α)
    {r t : α → γ} (hr : Uniform r) (ht : Uniform t)
    {S : Finset γ} (hc : S.card ≤ 4) (hs : ∀ a, r a - t a ∈ S) :
    (e.scaled q r).d₂ (e.scaled q t) ≤ 1e-26 := by
  have := e.finite
  have := e.nonempty
  obtain ⟨a⟩ := e.nonempty
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨_,hs a⟩
  have hi : info (fun a => r a - t a) ≤ 4 :=
    (info_le_log_card _ hs).trans ((log_le_sub_one_of_pos (by positivity)).trans
      ((sub_le_self _ zero_le_one).trans (by exact_mod_cast hc)))
  have h₂ : (e.read r).d₂ (e.read t) ≤ 16 := by
    apply (e.d₂_le_info hr ht).trans
    have ht' : √(info (fun a => r a - t a)) ≤ 2 :=
      (sqrt_le_iff).mpr ⟨by norm_num, hi.trans (by norm_num)⟩
    linarith only [ht']
  rw [e.d₂_scaled, inv_mul_le_iff₀ (β_pos q)]
  linarith only [h₂,β_lower q]

variable {γ : Type} [AddCommGroup γ]

-- First ignore rounding, and compare in reverse orientation to
-- have difference supported by the set of carries.
private lemma raw (v : σ) (hv : Uniform (s.label v))
    (e : K.Enc α) {r : α → γ} (hr : Uniform r) (f : γ → G) :
    let x := e.scaled q r * u.scaled q (s.label v)
    let F := (pad u).shift e (f ∘ r)
    (F.act x).d₂ x ≤ 1e-26 := by
  have := e.finite
  have := e.nonempty
  have := hr.finite
  dsimp only
  let R (x : α × G) := (r x.1,s.label v x.2)
  have hu : Uniform R := hr.prod hv
  let k := Pad.shear (s.label v ∘ f)
  rw [shift, ← e.scaled_prod u q hr hv, (e.prod u).act_scaled _ q _ hu,
    ← (e.prod u).scaled_map q hu k]
  obtain ⟨S,hc,hs⟩ := bin_carry (H q)
  classical
  apply four_bound _ _ (hu.comp (uniform_equiv _)) ((uniform_equiv k).comp hu)
    (S := S.image (fun c => (0,c))) (Finset.card_image_le.trans hc)
  rintro ⟨a,g⟩
  have carry : s.label v (g + f (r a)) - (s.label v g + s.label v (f (r a))) ∈ S := by
    rw [add_comm (s.label v g), ← sub_sub]
    unfold label
    rw [map_add]
    exact hs _ _
  refine Finset.mem_image.mpr ⟨_,carry,?_⟩
  simp [k,R]

omit [BackAPI] in
private lemma perturb {x y : Fl W} {F : W.G.Back.Arr} (i : F.Iso)
    (hx : x.host = F.src) (hy : y.host = F.src) (hf : F.tgt = F.src)
    (he : x.d₂ y ≤ 1e-26) (hm : (F.act x).d₂ x ≤ 1e-26) :
    y.d₂ (F.act y) ≤ 1e-23 := by
  have a := d₂_triangle (x := y) (y := x) (z := F.act y) (by wt) (by wt)
  rw [d₂_comm (y := x) (by wt)] at a
  have b := d₂_triangle (x := x) (y := F.act x) (z := F.act y) (by wt) (by wt)
  rw [i.push.d₂ hx hy,d₂_comm (y := F.act x) (by wt)] at b
  linarith only [a,b,he,hm]

private lemma calm [W.Strict] (hu : s.Usable (id : G → G)) :
    (pad u).Calm q 1e-23 (s.profile u id) := by
  intro α γ _ e r hr f v
  change K.Enc α at e
  change (e.scaled q r * s.profile u id v).d₂
    (((pad u).shift e (f ∘ r)).act (e.scaled q r * s.profile u id v)) ≤ 1e-23
  refine perturb ?_ ?_ ?_ ?_ ?_ (s.raw u v (hu v) e hr f)
  · rw [shift]; wt
  · rw [shift]; wt
  · rw [shift]; wt
  · rw [shift]; wt
  · rw [d₂_mul_left (e.scaled_pos q _) (by wt)]
    exact s.profile_error u hu v

end Seed

public theorem seeds [BackAPI] [Coh.Book.EncAPI] : Seeds where
  seed {W} _ _ _ {G} _ _ {D} {σ} _ _ q reach book _ hJ p ready := by
    obtain ⟨j,h⟩ := reach
    obtain ⟨K⟩ := book
    obtain ⟨s⟩ := seed_exists q ready.valid
    let v : σ := Classical.ofNonempty
    let l := Grid.top (p.c v).kill_self
    let u := K.encode (Seed.grid_binary l dvd_rfl h (p.c v))
    have hd : H q ∣ D := by rw [← h]; exact (H_dvd_B q).trans (B_dvd_N q j)
    exact ⟨_,_,s.bright u v hJ ready h, s.calm u (s.usable_grid l dvd_rfl hd)⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
