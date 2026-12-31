module

public import OAI.Geometry.PlaneColoring.Skeleton.OrbitPort
public import OAI.Geometry.PlaneColoring.Voices.Board
import OAI.Algebra.FiniteSupportSums

/-!
# Signed weight and degree

Lift the face-wise antisymmetric weights of the skeleton to ports.
For a gate g and one side, aggregate over faces with that triangle,
negating for the negative side. Taking the row sum gives the degree at
each port.

* At a single face and a port used by the face, the unsigned (before
  the side sign) row sum equals the total weight at the base vertex
  towards the target color. For tricolor faces, balance gives compatibility
  through a turn, and for bicolor faces gives zero.
* If there is no bad face using the port and both gate colors, balance
  between faces gives equality of degrees on the two sides.
* At a coherent center, positive-side degree is ±1 throughout the block,
  with sign given by the fan orientation.

-/

@[expose] public section

noncomputable section

open OAI.Algebra
namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices Voices.Side
open scoped Classical

variable (S : Skeleton)

/-- Edge weight on ports at a single face. -/
def raw (g : Gate) (f : S.F) (p q : S.Port) : ℚ :=
  if S.Link g p q then S.wt f p.base q.base else 0

def row (g : Gate) (f : S.F) (p : S.Port) : ℚ := ∑ᶠ q, S.raw g f p q

variable {g : Gate} {s : Side} {f : S.F} {p q : S.Port}

lemma link_A_imp (hl : S.Link g p q) : S.Link g.A q p :=
  ⟨S.adj_symm hl.adj, hl.right, by rw [Gate.A_A]; exact hl.left, hl.rev, hl.dir⟩

lemma link_A : S.Link g.A q p ↔ S.Link g p q :=
  ⟨fun hl => (by simpa only [Gate.A_A] using S.link_A_imp hl), S.link_A_imp⟩

lemma raw_A : S.raw g.A f q p = -S.raw g f p q := by
  simp only [raw, link_A]
  split
  · exact S.wt_anti ..
  · exact (neg_zero).symm

lemma raw_ne : S.raw g f p q ≠ 0 ↔ S.Link g p q ∧ S.wt f p.base q.base ≠ 0 := by
  simp [raw]

lemma raw_on (h : S.raw g f p q ≠ 0) : S.On g f p ∧ S.On g.A f q := by
  obtain ⟨hl, hw⟩ := S.raw_ne.mp h
  obtain ⟨hip, hiq, _⟩ := S.wt_ne hw
  exact ⟨S.on_of_points hl.left hip hiq hl.dir, S.on_of_points hl.right hiq hip hl.rev⟩

lemma row_ne (h : S.row g f p ≠ 0) : S.On g f p ∧ g.link 0 ∈ S.colors f := by
  obtain ⟨q,hq⟩ := exists_of_finsum_ne_zero h
  obtain ⟨hp,hq⟩ := S.raw_on hq
  exact ⟨hp, S.mem_colors.mpr ⟨_,hq.base,hq.ok.base⟩⟩

def towards (f : S.F) (v : S.V) (i : Fin 6) (w : S.V) : ℚ :=
  if S.color w = i then S.wt f v w else 0

lemma towards_ne {v w i} :
    S.towards f v i w ≠ 0 ↔ S.color w = i ∧ S.wt f v w ≠ 0 := by
  simp [towards]

lemma towards_finite (f v i) : HasFiniteSupport (S.towards f v i) :=
  (S.finite_adj v).subset (fun _ hw => (S.wt_ne (S.towards_ne.mp hw).2).2.2)

lemma row_on (hp : S.On g f p) :
    S.row g f p = ∑ᶠ v, S.towards f p.base (g.link 0) v := by
  have hr {q} (h : S.raw g f p q ≠ 0) :
      S.raw g f p q = S.towards f p.base (g.link 0) q.base := by
    have hl := (S.raw_ne.mp h).1
    have he : S.color q.base = g.link 0 := hl.right.base
    rw [raw, ite_eq_left hl, towards, ite_eq_left he]
  unfold row
  rw [← finsum_mem_support, ← finsum_mem_support (S.towards _ _ _)]
  refine finsum_mem_eq_of_bijOn Port.base ⟨?_,?_,?_⟩ (fun _ => hr)
  · intro q hq
    exact fun h => hq ((hr hq).trans h)
  · intro q hq q' hq'
    exact S.pointing_unique (S.raw_ne.mp hq).1.rev (S.raw_ne.mp hq').1.rev
  · intro v hv
    obtain ⟨he,hw⟩ := S.towards_ne.mp hv
    obtain ⟨_,hi,ha⟩ := S.wt_ne hw
    obtain ⟨q,hl,rfl⟩ := S.exists_link hp.ok ha he (S.points_of_on hp hi he)
    exact ⟨q, S.raw_ne.mpr ⟨hl,hw⟩, rfl⟩

lemma row_center (hp : S.Ok g p) (hc : S.Center p.base) :
    S.row g f p = S.wt f p.base p.slot := by
  obtain ⟨q,hl,he⟩ := S.exists_link hp (p.adj hc) (hp.slot hc) (fun _ => rfl)
  rw [row, finsum_eq_single _ q, raw, ite_eq_left hl, he]
  intro r hne
  by_contra h
  have hl' := (S.raw_ne.mp h).1
  exact hne (S.pointing_unique hl'.rev hl.rev ((hl'.dir hc).symm.trans he.symm))

lemma third_color (h : S.row g f p ≠ 0) :
    ∃ i, i ≠ g.base ∧ i ≠ g.link 0 ∧ S.colors f = {g.base, g.link 0, i} := by
  obtain ⟨hp,hm⟩ := S.row_ne h
  have hm' := S.mem_colors.mpr ⟨_,hp.base,hp.ok.base⟩
  have : ∃ v, S.wt f p.base v ≠ 0 ∧ S.color v ≠ g.link 0 := by
    by_contra! hn
    apply h
    rw [S.row_on hp, ← S.wt_vertex f p.base]
    refine finsum_congr fun v => ?_
    unfold towards
    split
    · rfl
    · rename_i hne
      exact (by_contra fun h => hne (hn v h)).symm
  obtain ⟨v,hw,hne⟩ := this
  obtain ⟨_,hi,ha⟩ := S.wt_ne hw
  have hmv := S.mem_colors.mpr ⟨_,hi,rfl⟩
  have hn : S.color v ≠ g.base := hp.ok.base ▸ (S.adj_color ha).symm
  refine ⟨_,hn,hne,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp [Finset.insert_subset_iff, hm, hm', hmv]
  · simpa [g.ne, hn.symm, hne.symm] using S.card_colors f

lemma row_rot (hf : S.colors f = g.tri plus) :
    S.row g.R f (S.rot g p) = - S.row g f p := by
  have ho : S.On g.R f (S.rot g p) ↔ S.On g f p :=
    S.rot_on (by simp [hf,Gate.tri]) (by simp [hf,Gate.tri])
  by_cases hp : S.On g f p
  swap
  · have hl : S.row g.R f (S.rot g p) = 0 :=
      by_contra fun h => hp (ho.mp (S.row_ne h).1)
    have hr : S.row g f p = 0 := by_contra fun h => hp (S.row_ne h).1
    rw [hl, hr, neg_zero]
  rw [S.row_on hp, S.row_on (ho.mpr hp), rot_base, Gate.R_link, add_zero,
    eq_neg_iff_add_eq_zero, ← finsum_add_distrib (S.towards_finite ..) (S.towards_finite ..)]
  refine Eq.trans (finsum_congr (g:=S.wt f p.base) fun v => ?_) (S.wt_vertex f p.base)
  by_cases hw : S.wt f p.base v = 0
  · simp [towards,hw]
  obtain ⟨_,hi,ha⟩ := S.wt_ne hw
  have hn : S.color v ≠ g.base := hp.ok.base ▸ (S.adj_color ha).symm
  have hmv := S.mem_colors.mpr ⟨_,hi,rfl⟩
  simp [hf,Gate.tri,hn] at hmv
  rcases hmv with h|h <;> simp [towards,h,g.inj.eq_iff]

lemma row_swap (k : S.F → ℚ) :
    ∑ᶠ f, k f * S.row g f p = ∑ᶠ q, ∑ᶠ f, k f * S.raw g f p q := by
  simp only [row, mul_finsum]
  refine finsum_comm_of_finite_rows (S.finite_faces p.base) ?_ ?_
  · exact fun _ _ h => (S.raw_on (right_ne_zero_of_mul h)).1.base
  · intro f
    apply (S.finite_port_preimage (S.finite_inc f)).subset
    exact fun _ h => (S.raw_on (right_ne_zero_of_mul h)).2.base

lemma row_sum : ∑ᶠ f, S.row g f p = 0 := by
  have h := S.row_swap (g:=g) (p:=p) (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  by_cases hl : S.Link g p q
  · simp [raw,hl,S.wt_edge]
  · simp [raw,hl]

def coeff (g : Gate) (s : Side) (f : S.F) : ℚ :=
  if S.colors f = g.tri s then if s = plus then 1 else -1 else 0

def w (g : Gate) (s : Side) (p q : S.Port) : ℚ :=
  ∑ᶠ f, S.coeff g s f * S.raw g f p q

def m (g : Gate) (s : Side) (p : S.Port) : ℚ :=
  ∑ᶠ f, S.coeff g s f * S.row g f p

lemma w_link (h : S.w g s p q ≠ 0) : S.Link g p q := by
  obtain ⟨f,hf⟩ := exists_of_finsum_ne_zero h
  exact (S.raw_ne.mp (right_ne_zero_of_mul hf)).1

lemma w_A (g s p q) : S.w g.A s.flip q p = S.w g s p q := by
  unfold w
  refine finsum_congr fun f => ?_
  rw [S.raw_A]
  simp only [coeff, Gate.A_tri]
  split
  · cases s <;> simp [Side.flip]
  · simp

lemma w_finite (g s p) : (support (S.w g s p)).Finite :=
  (S.finite_port_preimage (S.finite_adj p.base)).subset fun _ h => (S.w_link h).adj

lemma w_face (h : S.w g plus p q ≠ 0) :
    ∃ f, S.On g f p ∧ S.On g.A f q ∧ g.link 1 ∈ S.colors f := by
  obtain ⟨f,hf⟩ := exists_of_finsum_ne_zero h
  obtain ⟨hp,hq⟩ := S.raw_on (right_ne_zero_of_mul hf)
  have hc := left_ne_zero_of_mul hf
  simp [coeff] at hc
  exact ⟨f,hp,hq,by simp [hc,Gate.tri]⟩

lemma m_rot (g p) : S.m g.R minus (S.rot g p) = S.m g plus p := by
  unfold m
  refine finsum_congr fun f => ?_
  by_cases hf : S.colors f = g.tri plus
  · rw [S.row_rot hf]
    simp [coeff,g.R_tri,hf]
  · simp [coeff,g.R_tri,hf]

lemma m_coh (hh : ∀ T, g.Bad T → S.Mark p T → g.link 0 ∉ T) :
    S.m g plus p = S.m g minus p := by
  have hfin (s) : HasFiniteSupport (fun f => S.coeff g s f * S.row g f p) :=
    (S.finite_faces p.base).subset fun _ h => (S.row_ne (right_ne_zero_of_mul h)).1.base
  unfold m
  rw [← sub_eq_zero, ← finsum_sub_distrib (hfin _) (hfin _)]
  refine Eq.trans (finsum_congr fun f => ?_) (S.row_sum (g:=g) (p:=p))
  by_cases hz : S.row g f p = 0
  · simp [hz]
  obtain ⟨i, h₁,h₂,hf⟩ := S.third_color hz
  rcases g.tri_or_bad _ h₁ h₂ with rfl|rfl|hb
  · change S.colors f = g.tri plus at hf
    simp [coeff,hf,g.tri_ne]
  · change S.colors f = g.tri minus at hf
    simp [coeff,hf,g.tri_ne.symm]
  · rw [← hf] at hb
    obtain ⟨hp,hm⟩ := S.row_ne hz
    exact (hh _ hb ⟨f,hp.base,rfl⟩ hm).elim

lemma m_center (hp : S.Ok g p) (hc : S.Center p.base) (hh : S.Coherent g p.base) :
    S.m g plus p = S.sign g p.base := by
  unfold m
  rw [← S.sum_wt_center hc hp.base hh (p.adj hc) (hp.slot hc)]
  refine finsum_congr fun f => ?_
  rw [S.row_center hp hc]
  simp [coeff,ite_mul]

def board : Board S.Port where
  ok := S.Ok
  B := S.B
  rot := S.rot
  test := S.Test
  center p := S.Center p.base
  mark := S.Mark
  w := S.w
  m := S.m
  B_ok := S.B_ok
  B_finite := S.B_finite
  B_rot := S.B_rot
  rot_normal := S.rot_normal
  mark_rot _ _ _ := Iff.rfl
  mark_base hp hm := S.mark_base hp hm
  mark_test := S.mark_test
  w_ok h := (S.w_link h).left
  w_A := S.w_A
  w_finite := S.w_finite
  w_test h := S.link_test (S.w_link h)
  compare ht h := S.link_compare ht (S.w_link h)
  corner h := by
    obtain ⟨_,hp,hq,hf⟩ := S.w_face h
    exact S.corner hp hq hf
  m_eq _ _ _ := S.row_swap _
  m_rot := S.m_rot
  m_coh _ := S.m_coh
  shield hc hh h hb := S.coherent_iff.mp
    (S.link_shield (S.w_link h) hc (S.coherent_iff.mpr hh) hb)

end OAI.Geometry.PlaneColoring.Skeleton
