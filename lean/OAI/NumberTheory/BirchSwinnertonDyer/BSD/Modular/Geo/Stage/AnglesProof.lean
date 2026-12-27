module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Spokes

/-!
# Angles: cusp expansion and Kummer calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E
open Filter Topology

namespace Stage

variable {q : Nat.Primes} (s : Stage q)

/-! ## Disk formulas -/

lemma widthF (k : Khat) : Width s.F (includeG k) (s.N*q.val) :=
  Width.principal le_rfl k

section

variable {k : Khat} (hk : k q = 1)

private lemma cl_gq (σ : Gq q) (z : DiskFrac q) :
    DiskFrac.complexLaur (σ • z) =
    GF.coeffMap (atGal q σ) (DiskFrac.complexLaur z) := by
  ext i
  rw [DiskFrac.complexLaur_gq, laurMap_coeff, GF.coeffMap_coeff]
  rfl

lemma disk_frob (f : E s.I) :
    (s.widthI hk).disk q (localGal q s.I (Fq q) f) =
    Fq q • (s.widthI (tagR_mul hk)).disk q f := by
  apply DiskFrac.complexLaur_injective
  rw [Width.complexLaur_disk, localGal_def, s.series_frob hk, cl_gq, Width.complexLaur_disk]

lemma disk_frob_w (f : E s.G) :
    (s.widthI hk).disk q (localGal q s.I (Fq q) (s.w (E.pull s.IG f))) =
    DiskFrac.dilate q.val (Fq q • (s.widthG k).disk q f) := by
  apply DiskFrac.complexLaur_injective
  rw [s.disk_frob hk, cl_gq, Width.complexLaur_disk, s.series_w_pull hk, GF.coeffMap_dilate,
    DiskFrac.complexLaur_dilate, cl_gq, Width.complexLaur_disk]

lemma disk_side (i : ZMod q) :
    ∃ c : ℂˣ, ∃ h : Red (atPlace q c) 1, ∀ f : E s.I,
      (s.widthAll (side q k i)).disk q f =
      DiskFrac.rotate c h.le ((s.widthI (tagR_mul hk)).disk q (s.w f)) := by
  obtain ⟨b,hb,hi⟩ := exists_lift_dvd s.cop i
  refine ⟨_, qzeta_red (spin_pow _ _ s.pos hb), fun f => ?_⟩
  apply DiskFrac.complexLaur_injective
  rw [Width.complexLaur_disk, series_side s hk f hb hi,
    DiskFrac.complexLaur_rotate, Width.complexLaur_disk]

lemma disk_inertia {τ : Gq q} (hτ : τ ∈ Iq q) (f : E s.I) :
    (s.widthI hk).disk q (localGal q s.I τ f) = τ • (s.widthI hk).disk q f := by
  apply DiskFrac.complexLaur_injective
  rw [Width.complexLaur_disk, localGal_def, s.series_inertia hk hτ,
    cl_gq, Width.complexLaur_disk]

end

lemma disk_prod (f : E s.I) (k : Khat) :
    (s.widthAll k).disk q (E.pull s.IG (s.row.prod f)) =
    (s.widthAll k).disk q f * ∏ i, (s.widthAll (side q k i)).disk q f := by
  apply DiskFrac.complexLaur_injective
  simp only [Width.complexLaur_disk, map_mul, map_prod]
  exact s.series_row_prod f k

lemma disk_sum (f : E s.I) (k : Khat) :
    (s.widthAll k).disk q (E.pull s.IG (s.row.sum f)) =
    (s.widthAll k).disk q f + ∑ i, (s.widthAll (side q k i)).disk q f := by
  apply DiskFrac.complexLaur_injective
  simp only [Width.complexLaur_disk, map_add, map_sum]
  exact s.series_row_sum f k

/-! ## Two signs of vertices -/

variable {k : Khat}

lemma red_w (hk : k q = 1) {f : E s.G} {a} (h : Red ((s.widthG k).disk q f) a) :
    Red ((s.widthI hk).disk q (localGal q s.I (Fq q) (s.w (E.pull s.IG f)))) (a ^ q.val) := by
  rw [s.disk_frob_w hk]
  exact DiskFrac.red_dilate_frob h

lemma plus_tag (hk : k q = 1) : s.Plus (tag q s.I k) := by
  refine ⟨tag_gauss _ _ _,?_⟩
  have h := red_self ((s.widthG k).fresh q).norm.le
  have hw := s.red_w hk h
  rw [localGal_w, pull_j, localGal_j] at hw
  rw [tag_apply (s.widthI hk), map_sub, map_pow, ← pull_j s.IG]
  rw [← pull_j s.IG] at hw
  rw [Width.disk_pull]
  exact (hw.close (h.pow _)).mpr rfl

lemma side_widget (hk : k q = 1) (i : ZMod q) :
    tag q s.I (side q k i) = (tag q s.I (tagR q*k)).comap s.w.toAlgHom := by
  obtain ⟨c,h,e⟩ := s.disk_side hk i
  refine Widget.ext fun f => ?_
  rw [tag_apply (s.widthAll _), e, DiskFrac.norm_rotate _ (h.norm_iff.mpr one_ne_zero),
    Widget.comap_apply, tag_apply (s.widthI (tagR_mul hk))]
  rfl

lemma plus_side (hk : k q = 1) (i : ZMod q) :
    s.Plus ((tag q s.I (side q k i)).comap s.w.toAlgHom) := by
  rw [← plus_symm, s.side_widget hk]
  have e := Widget.comap_symm_cancel (tag q s.I (tagR q*k)) s.w.symm
  rw [AlgEquiv.symm_symm] at e
  rw [e]
  exact s.plus_tag (tagR_mul hk)

def diff : E s.I := s.w (j s.I) - j s.I ^ q.val

lemma wtwice_diff : s.w (s.w s.diff) = s.diff := by
  simp [diff,w_twice_j]

variable {s} {v : Widget q (E s.I)}

lemma Plus.small (h : s.Plus v) : v s.diff < 1 := h.2

open Polynomial in
lemma Plus.big (h : s.Plus v) : v (s.w s.diff) = 1 := by
  have j0 := red_self h.1.fresh.norm.le
  have wt : Red (v.pt (s.w (j s.I))) (red (v.pt (j s.I)) ^ q.val) :=
    (j0.pow _).congr (by rw [norm_sub_rev, ← map_pow, ← map_sub, v.norm_pt]; exact h.small)
  rw [diff, map_sub, map_pow, w_twice_j, ← Widget.norm_pt, map_sub, map_pow]
  apply (j0.sub (wt.pow _)).norm_iff.mpr
  intro e
  apply h.1.fresh.res
  refine ⟨X - X^(q.val*q.val), ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h'
    exact (one_lt_mul_of_lt_of_le q.prop.one_lt q.prop.one_lt.le).ne
      (by simpa using congrArg natDegree h')
  · simpa only [map_sub, map_pow, aeval_X, pow_mul] using e

lemma Plus.excludes (h : s.Plus v) : ¬ s.Plus (v.comap s.w.toAlgHom) :=
  fun g => g.small.ne h.big

private lemma tag_eq {U : Level} {k l : Khat} (h : k⁻¹ * l ∈ U.compact) :
    tag q U l = tag q U k :=
  (tag_same (by rw [←map_inv, ←map_mul]; exact h)).symm

lemma vertex_shape (h : v.Gauss (j s.I)) :
    ∃ k : Khat, k q = 1 ∧ (v = tag q s.I k ∨ ∃ i, v = tag q s.I (side q k i)) := by
  obtain ⟨l,rfl⟩ := h.exists_tag
  obtain ⟨k,hk,_,e⟩ := s.tags l
  refine ⟨k,hk,e.imp tag_eq ?_⟩
  rintro ⟨i,hi⟩
  exact ⟨i,tag_eq hi⟩

lemma vertex_signs (h : v.Gauss (j s.I)) : s.Plus v ∨ s.Plus (v.comap s.w.toAlgHom) := by
  rcases vertex_shape h with ⟨k,hk,rfl|⟨i,rfl⟩⟩
  · exact .inl (s.plus_tag hk)
  · exact .inr (s.plus_side hk i)

lemma Plus.tag_form (h : s.Plus v) : ∃ k : Khat, k q = 1 ∧ v = tag q s.I k := by
  rcases vertex_shape h.1 with ⟨k,hk,rfl|⟨i,rfl⟩⟩
  · exact ⟨_,hk,rfl⟩
  · exact (h.excludes (s.plus_side hk i)).elim

/-! ## Density by additive trace -/

def cut (s : Stage q) (n : ℕ) : E s.I :=
  s.w s.diff ^ n * recip (s.diff ^ n + s.w s.diff ^ n)

private lemma cutoff {K : Type*} [NormedField K] {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ = 1) :
    Tendsto (fun n : ℕ => b^n / (a^n + b^n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => a^n / (b^n + a^n)) atTop (𝓝 0) := by
  have nz (n : ℕ) : b^n ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (by rw [hb]; exact one_pos))
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖a / b‖ < 1 by rwa [norm_div,hb,div_one])
  constructor
  · have ht := (tendsto_const_nhds (x := (1 : K))).div (h.add_const 1) (by simp)
    rw [zero_add,div_one] at ht
    refine ht.congr (fun n => ?_)
    change 1 / ((a/b)^n + 1) = _
    symm
    rw [← div_div_div_cancel_right₀ (nz n), add_div,div_self (nz n),div_pow]
  · have ht := h.div (h.const_add 1) (by simp)
    rw [zero_div] at ht
    refine ht.congr (fun n => ?_)
    change (a/b)^n / (1 + (a/b)^n) = _
    symm
    rw [← div_div_div_cancel_right₀ (nz n), add_div,div_self (nz n),div_pow]

private lemma cut_disk (s : Stage q) (k : Khat) (n : ℕ) :
    let d := (s.widthAll k).disk q
    d (s.cut n) = (d (s.w s.diff))^n / (d s.diff ^ n + (d (s.w s.diff))^n) := by
  let φ := ((s.widthAll k).disk q).toRingHom
  change φ _ = φ _ ^ _ / (φ _ ^ _ + φ _ ^ _)
  rw [cut,map_mul,map_recip,map_add,map_pow,map_pow,div_eq_mul_inv]

lemma cut_here (hk : k q = 1) :
    Tendsto (fun n => (s.widthAll k).disk q (s.cut n)) atTop (𝓝 1) := by
  simp_rw [cut_disk]
  apply (cutoff _ _).1
  · rw [← tag_apply]
    exact (s.plus_tag hk).small
  · rw [← tag_apply]
    exact (s.plus_tag hk).big

lemma cut_side (hk : k q = 1) (i : ZMod q) :
    Tendsto (fun n => (s.widthAll (side q k i)).disk q (s.cut n)) atTop (𝓝 0) := by
  simp_rw [cut_disk]
  apply (cutoff _ _).2
  · rw [← tag_apply]
    exact (s.plus_side hk i).small
  · rw [← tag_apply, ← s.wtwice_diff]
    exact (s.plus_side hk i).big

def approximate (s : Stage q) (f : E s.I) (n : ℕ) : E s.G := s.row.sum (s.cut n * f)

lemma tendsto_trace (hk : k q = 1) (f : E s.I) :
    Tendsto (fun n => (s.widthAll k).disk q (E.pull s.IG (s.approximate f n))) atTop
      (𝓝 ((s.widthAll k).disk q f)) := by
  simp only [approximate,disk_sum,map_mul]
  have a := (cut_here (s := s) hk).mul_const ((s.widthAll k).disk q f)
  have b := tendsto_finsetSum Finset.univ fun i _ =>
    (cut_side (s := s) hk i).mul_const ((s.widthAll (side q k i)).disk q f)
  simpa using a.add b

lemma Plus.dense (h : s.Plus v) : v.Densifies (E.pull s.IG) := by
  obtain ⟨k,hk,rfl⟩ := h.tag_form
  intro f ε hε
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp (tendsto_trace hk f)) ε hε).exists
  exact ⟨s.approximate f n, by rw [tag_apply (s.widthAll _),map_sub, ←dist_eq_norm]; exact hn⟩

lemma Plus.by_trace (h : s.Plus v) (f : E s.I) :
    Tendsto (fun n => v.comap (E.pull s.IG) (s.approximate f n)) atTop (𝓝 (v f)) := by
  obtain ⟨k,hk,rfl⟩ := h.tag_form
  simp only [Widget.comap_apply,tag_apply (s.widthAll k)]
  exact (tendsto_trace hk f).norm

lemma Plus.unique (h : s.Plus v) {w} (g : s.Plus w)
    (e : v.comap (E.pull s.IG) = w.comap (E.pull s.IG)) : v = w := by
  refine Widget.ext fun f => tendsto_nhds_unique (h.by_trace f) ?_
  rw [e]
  exact g.by_trace f

variable (s)

lemma family : Bad.Plus (j s.G) (j s.I) (E.pull s.IG) s.Plus where
  gauss _ h := h.1
  image _ h := by rw [Widget.gauss_comap,pull_j]; exact h.1
  dense _ h := h.dense
  unique v hv := by
    apply existsUnique_of_exists_of_unique
    · obtain ⟨l,rfl⟩ := hv.exists_tag
      obtain ⟨k,hk,h,_⟩ := s.tags l
      rw [tag_eq h]
      exact ⟨_,s.plus_tag hk,Widget.ext (tag_pull _)⟩
    · exact fun _ _ a b => a.1.unique b.1 (a.2.trans b.2.symm)

/-! ## Kummer calculation -/

variable {m : ℕ}

private lemma normed_rep {U : Level} (hm : ¬ q.val ∣ m) (x : Kummer m U) (k : Khat) :
    ∃ f, x.Rep f ∧ tag q U k f = 1 := by
  obtain ⟨f,hf⟩ := Kum.rep_exists x
  obtain ⟨c,hc⟩ := tag_value q k f
  have pos := (tag q U k).pos_unit hf.isUnit
  have nz : c ≠ 0 := by rintro rfl; rw [map_zero,norm_zero] at hc; exact pos.ne hc
  have rep : (0 : Kum m ℂ).Rep c⁻¹ :=
    ⟨isUnit_iff_ne_zero.mpr (inv_ne_zero nz),
      Kum.unit_zero'.mpr (IsAlgClosed.exists_pow_nat_eq _ (prime_pos hm))⟩
  refine ⟨f * algebraMap ℂ _ c⁻¹, ?_, ?_⟩
  · simpa only [map_zero, add_zero] using hf.add (rep.map (algebraMap ℂ (E U)))
  · rw [map_mul,Widget.scalar,map_inv₀,norm_inv,hc,mul_inv_cancel₀ pos.ne']

lemma hush_w_proof (hm : ¬ q.val ∣ m) (x : Kummer m s.G) :
    s.Hush (Fq q • s.W (s.pull x) - q.val • s.pull x) := by
  intro v hv
  obtain ⟨k,hk,rfl⟩ := hv.tag_form
  obtain ⟨f,hf,n⟩ := normed_rep hm x k
  rw [tag_apply (s.widthG k)] at n
  have p := hf.map (E.pull s.IG)
  refine Widget.silent_sub.mpr (Widget.eq_of_close hm
    ((p.map s.w).map (localGal q s.I (Fq q))) (p.pow q.val) ?_)
  simp only [tag_apply (s.widthI hk), map_sub, map_pow, Width.disk_pull, norm_pow, n, one_pow]
  exact ((s.red_w hk (red_self n.le)).close ((red_self n.le).pow _)).mpr rfl

lemma red_side_product (hk : k q = 1) {f : E s.I} {a}
    (h : Red ((s.widthI (tagR_mul hk)).disk q (s.w f)) a) :
    Red (∏ i, (s.widthAll (side q k i)).disk q f) (a ^ q.val) := by
  have r (i : ZMod q) : Red ((s.widthAll (side q k i)).disk q f) a := by
    obtain ⟨c,hc,e⟩ := s.disk_side hk i
    rw [e]
    exact DiskFrac.red_rotate h _ hc
  simpa [ZMod.card] using Red.prod (s := Finset.univ) (fun i _ => r i)

lemma red_frob (hk : k q = 1) {f : E s.I} {a}
    (h : Red ((s.widthI (tagR_mul hk)).disk q f) a) :
    Red ((s.widthAll k).disk q (localGal q s.I (Fq q) f)) (a ^ q.val) := by
  rw [(s.widthI hk).disk_mul q.val, s.disk_frob hk]
  exact DiskFrac.red_dilate_frob h

lemma hush_trace_proof (hm : ¬ q.val ∣ m) (x : Kummer m s.I) :
    s.Hush (s.pull (s.Tr x) - (x + Fq q • s.W x)) := by
  intro v hv
  obtain ⟨k,hk,rfl⟩ := hv.tag_form
  obtain ⟨f,hf,n⟩ := normed_rep hm x (side q k 0)
  rw [s.side_widget hk, Widget.comap_apply, tag_apply (s.widthI (tagR_mul hk)),
    AlgEquiv.coe_toAlgHom] at n
  have r := red_self n.le
  refine Widget.silent_sub.mpr (Widget.eq_of_close hm
    ((hf.map s.row.prod).map (E.pull s.IG))
    (hf.add ((hf.map s.w).map (localGal q s.I (Fq q)))) ?_)
  simp only [tag_apply (s.widthAll _), map_sub, disk_prod, map_mul]
  rw [← mul_sub,norm_mul,norm_mul]
  refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr (hf.isUnit.map _).ne_zero)
  rw [(s.red_frob hk r).norm_iff.mpr (pow_ne_zero _ (red_ne.mpr n))]
  exact ((s.red_side_product hk r).close (s.red_frob hk r)).mpr rfl

/-! ## Inertia and upper unipotents -/

private lemma tag_prox {T : Type} {U : Level} {d : ℕ}
    (w : Width U (includeG k) d) {f g : T → E U} {τ : Gq q} (hτ : τ ∈ Iq q)
    (e : ∀ x, w.disk q (f x) = τ • w.disk q (g x)) :
    (tag q U k).Prox f g := by
  apply Widget.Prox.symm
  constructor
  · intro x
    rw [tag_apply w, tag_apply w, e, DiskFrac.norm_gq]
  · intro x hx
    rw [tag_apply w] at hx
    rw [tag_apply w,map_sub,e]
    exact ((red_self hx).close (DiskFrac.red_inertia (red_self hx) hτ)).mpr rfl

lemma prox_inertia : Bad.ProxInertia (j s.I) (localGal q s.I) := by
  intro v hv τ hτ
  rcases vertex_shape hv with ⟨k,hk,rfl|⟨i,rfl⟩⟩
  · exact tag_prox (s.widthI hk) hτ (s.disk_inertia hk hτ)
  · have p : (tag q s.I (tagR q*k)).Prox (localGal q s.I τ) id :=
      tag_prox (s.widthI (tagR_mul hk)) hτ (s.disk_inertia (tagR_mul hk) hτ)
    rw [s.side_widget hk]
    constructor
    · intro f
      simpa only [Widget.comap_apply, AlgEquiv.coe_toAlgHom,id, ←localGal_w]
        using p.norm (s.w f)
    · intro f
      simpa only [Widget.comap_apply,AlgEquiv.coe_toAlgHom,map_sub,id, ←localGal_w]
        using p.near (s.w f)

lemma hush_inertia_proof (hm : ¬ q.val ∣ m) (x : Kummer m s.I)
    {τ : Gq q} (hτ : τ ∈ Iq q) :
    s.Hush (τ • x - x) := by
  intro v hv
  have p : v.Prox (localGal q s.I τ) (RingHom.id _) := s.prox_inertia _ hv.1 _ hτ
  have lvl : v.Level := by
    obtain ⟨k,rfl⟩ := hv.1.exists_tag
    exact tag_value _ _
  apply Widget.silent_sub.mpr
  simpa only [map_localGal, Kum.map_id (RingHom.id _) (fun _ => rfl)] using
    p.kum_eq hm lvl (E.above s.I τ) x

private def localConj (q : Nat.Primes) (k : Khat) (a : GL2 (ZMod q)) : GL2 (ZMod q) :=
  (reduceK q (k q))⁻¹ * a * reduceK q (k q)

private lemma eval_conj (k l : Khat) (hl : l ∈ s.G.compact)
    (a : GL2 (ZMod q)) (e : reduceK q (l q) = a) (f : E s.F) :
    eval (includeG k) (s.deckF (localConj q k a) f) = eval (includeG (l*k)) f := by
  have he : localConj q k a = reduceK q ((k⁻¹*l*k) q) := by simp [localConj,e]
  have hn : k⁻¹*l*k ∈ s.G.compact :=
    Subgroup.Normal.conj_mem' inferInstance _ hl k
  rw [he,s.deckF_stabilizer _ hn,eval_deck_int]
  simp [← mul_assoc]

private lemma inertia_eval (k : Khat) {τ : Gq q} (hτ : τ ∈ Iq q) (f : E s.F) :
    eval (includeG k) (s.deckF (localConj q k (GL2.diag 1 (tameCyclo q τ))) f) =
    eval (includeG (D (atGal q τ)*k)) f := by
  apply s.eval_conj
  · rw [Level.mem_compact]
    intro l
    rcases eq_or_ne l q with rfl|hl
    · simp
    · simp [D_inertia hτ hl]
  · rw [D_apply,cycHat_atGal,reduceK_diag,map_one]
    congr 1
    rw [tameCyclo_eq]
    apply Units.ext
    rw [coe_reduceUnit,cyc_toZMod]

private lemma inertia_F (k : Khat) {τ : Gq q} (hτ : τ ∈ Iq q) :
    (tag q s.F k).Prox (localGal q s.F τ)
      (s.deckF (localConj q k (GL2.diag 1 (tameCyclo q τ)))) := by
  refine tag_prox (s.widthF k) hτ (fun f => DiskFrac.complexLaur_injective ?_)
  rw [cl_gq, Width.complexLaur_disk, Width.complexLaur_disk, localGal_def,
    Width.series_gal_int, Width.series_eq, Width.series_eq, inertia_eval s k hτ]

private lemma translate_eval (k : Khat) (u : ZMod q) {b : ℤ}
    (hb : (s.N : ℤ) ∣ b) (hu : (b : ZMod q) = u) (f : E s.F) :
    eval (includeG k) (s.deckF (localConj q k (GL2.upper u)) f) =
    GF.F.slash (GQ.upper (-b)) (eval (includeG k) f) := by
  rw [s.eval_conj k (Khat.upper b), map_mul, ← rat_upper_int, eval_rat, GQ.inv_upper]
  · obtain ⟨z,rfl⟩ := hb; simp [G,Level.mem_principal]
  · simp [hu]

private lemma translate_disk (k : Khat) (u : ZMod q) :
    ∃ c : ℂˣ, ∃ h : Red (atPlace q c) 1, ∀ f : E s.F,
      (s.widthF k).disk q (s.deckF (localConj q k (GL2.upper u)) f) =
      DiskFrac.rotate c h.le ((s.widthF k).disk q f) := by
  obtain ⟨b,hb,hu⟩ := exists_lift_dvd s.cop u
  refine ⟨_,qzeta_red (spin_pow _ _ s.pos hb), fun f => Width.equal_disk _ ?_⟩
  rw [translate_eval s k u hb hu, GF.F.mer_slash, DiskFrac.complexLaur_rotate]
  exact ((s.widthF k).disk_q q f).upper _

private lemma translate_F (k : Khat) (u : ZMod q) :
    (tag q s.F k).Prox (s.deckF (localConj q k (GL2.upper u))) id := by
  obtain ⟨c,h,e⟩ := s.translate_disk k u
  apply Widget.Prox.symm
  constructor
  · intro f
    rw [tag_apply (s.widthF k), tag_apply (s.widthF k), e,
      DiskFrac.norm_rotate _ (h.norm_iff.mpr one_ne_zero)]
    rfl
  · intro f hf
    rw [id, tag_apply (s.widthF k)] at hf
    rw [id, tag_apply (s.widthF k), map_sub, e]
    exact ((red_self hf).close (DiskFrac.red_rotate (red_self hf) _ h)).mpr rfl

lemma prox_outer {τ : Gq q} (hτ : τ ∈ Iq q) :
    Bad.ProxOuter s.deckF (j s.F) (localGal q s.F τ) (tameCyclo q τ) := by
  intro v hv
  obtain ⟨k,rfl⟩ := hv.exists_tag
  exact ⟨reduceK q (k q), s.inertia_F k hτ, s.translate_F k⟩

theorem angles_proof : Spokes s where
  plus := s.family
  signs := vertex_signs
  hush_W := s.hush_w_proof
  hush_Tr := s.hush_trace_proof
  hush_inertia := s.hush_inertia_proof
  inertia := s.prox_inertia
  outer := s.prox_outer

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
