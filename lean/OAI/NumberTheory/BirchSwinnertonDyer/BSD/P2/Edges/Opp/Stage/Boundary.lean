module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Defect


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp.Stage

open SharedCat

variable {O : H.Arith}

/-- Limiting rank, for stable families. -/
def endSize (S : Stage O) (X : S.Family) : ℝ :=
  limUnder atTop (fun w => size (X w))

def edge (S : Stage O) (p : Profile) (v : ℝ) {b : ℝ} (x : Cut (S.T b)) :
    Cut (S.T v ⧓ S.T b) :=
  S.tri v b p ⊓ rc (S.T v) x

variable {S : Stage O} [S.Laws] [S.Local] {w a b c : ℝ}

variable (S) in
omit [S.Local] in
theorem width (hw : 0 < w) : dim (S.T w) = w := by
  rw [S.dim_T,posPart_of_nonneg hw.le]

variable [Gigs O]
namespace Fan
variable {s : Split w a c} {x : Cut (S.T w)} {y : Cut (S.T a)} {z : Cut (S.T c)}
variable {u : Cut (S.T w)} (h : S.Fan s x y z) (hu : S.Sync u) (hz : S.Sync z)
include h hu hz

/-- Choose a transverse slot, padding the right leg and taking the
quotient killing this sum. -/
theorem pad {t ε : ℝ} (ht : 0 < t) (htu : t < cod u) (htz : t < cod z) (hε : 0 < ε) :
    ∃ q : Profile, q.Phase S.F ∧ q.mu = t ∧ size (S.slot w q) = t ∧
      size (u ⊓ S.slot w q) < ε ∧
      ∃ H : S.Horizontal c, (H.L s).Sends x y ∧ (H.L s).Sends (S.slot w q) ⊥ := by
  have hw := htu.trans_le ((cod_le u).trans (S.width s.pos).le)
  obtain ⟨q,hq,he,hi⟩ := S.transverse_slot hu ht htu.le hw hε
  refine ⟨q,hq,he,(S.size_slot_of_le hq.nonneg (he.le.trans hw.le)).trans he,hi,?_⟩
  have hc : 0 < cod (z ⊔ S.slot c q) := by
    have g := size_sup_le z (S.slot c q)
    rw [S.size_slot _ hq.nonneg, he] at g
    unfold cod at *
    linarith only [g,htz,min_le_right c⁺ t]
  obtain ⟨H,hk⟩ := Horizontal.exists_through s.right
    (hz.sup (S.sync_slot hq s.right) s.right) hc
  exact ⟨H,H.sends_of s h (hk.mono le_sup_left),H.kill s hq (hk.mono le_sup_right)⟩

theorem budget (inc : x ≤ u) (hu' : size u ≤ a) (hz' : size z < c) :
    size x ≤ size y + size z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t,l,r⟩ := exists_between (max_lt (sub_pos.mpr hz')
    (sub_lt_self (c-size z) (half_pos hε)))
  obtain ⟨tp,l⟩ := max_lt_iff.mp l
  have tu : t < cod u := by
    rw [cod,S.width s.pos]
    linarith only [r,size_nonneg z,hu',s.eq]
  obtain ⟨q,-,-,e,i,H,g,k⟩ := h.pad hu hz tp tu (by rwa [cod,S.width s.right]) (half_pos hε)
  have b := g.budget k
  rw [e,S.width s.pos,S.width s.left] at b
  linarith only [b,(size_mono (inf_le_inf inc le_rfl)).trans_lt i,s.eq,l]

end Fan

namespace Stable
variable {X Y Z : S.Family}
variable (hx : S.Stable X)
include hx

theorem anti (h : a < w) (ha : 0 < a) (hb : size (X w) ≤ a) : size (X w) ≤ size (X a) := by
  have s := Split.make (add_sub_cancel a w).symm ha (sub_pos.mpr h)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q,hq,e,i⟩ := S.transverse_slot (hx.sync s.pos) s.right
    (by rw [cod,S.width s.pos]; exact sub_le_sub_left hb _) (sub_lt_self _ ha) hε
  obtain ⟨H,k⟩ := Horizontal.slot_kernel s hq e
  have d := (H.sends s (hx.left s)).img_le
  rw [k.kernel_img,dirDist] at d
  linarith only [d,i]

theorem tendsto : Tendsto (fun w => size (X w)) atTop (𝓝 (S.endSize X)) := by
  obtain ⟨M,hM⟩ := hx.bound
  obtain ⟨B,hB⟩ := exists_gt (max 0 M)
  rw [max_lt_iff] at hB
  have ha : Antitone (fun w => size (X (max B w))) := by
    intro a w h
    rcases (max_le_max_left B h).eq_or_lt with e | h
    · exact (congrArg (fun a => size (X a)) e).ge
    have ha := hB.1.trans_le (le_max_left B a)
    exact hx.anti h ha (((hM _ (ha.trans h)).trans hB.2.le).trans (le_max_left ..))
  have lim := (tendsto_atTop_ciInf ha ⟨0,Set.forall_mem_range.mpr fun _ => size_nonneg _⟩).congr'
    (f₂ := fun w => size (X w))
    ((eventually_ge_atTop B).mono fun a h => by rw [max_eq_right h])
  rw [endSize,lim.limUnder_eq]
  exact lim

theorem nonneg : 0 ≤ S.endSize X := ge_of_tendsto' hx.tendsto fun _ => size_nonneg _

variable (hy : S.Stable Y) (hz : S.Stable Z)
include hy hz

theorem fan_subadd (s : Split w a c) :
    S.Fan s (X w ⊓ (Y w ⊔ Z w)) (X a ⊓ Y a) (X c ⊓ Z c) := by
  have h : S.Fan s (X w ⊓ (Y w ⊔ Z w)) (Y a) (Z c) :=
    ((hy.left s).sup (hz.right s)).mono inf_le_right (by simp) (by simp)
  intro N
  -- Retain also the X factor when applying h.
  let D := N.frame a c
  have g := le_inf (hx.left s N) (hx.right s N)
  rw [Frame.cap,Frame.cap,← res_inf] at g
  have e := le_inf (((N.dup s).chart.mono inf_le_left).trans g) (h N)
  rw [Frame.cap,← res_inf] at e
  refine e.trans (D.mono (Eventually.of_forall fun _ => ?_))
  change ((X a ⊠ X c) ⊓ (Y a ⊞ₑ Z c)) ≤ _
  rw [rect_inf_plus]
  exact sup_le (rect_le_plus_of_left le_rfl) (rect_le_plus_of_right le_rfl)

theorem subadd :
    S.endSize (X ⊓ (Y ⊔ Z)) ≤ S.endSize (X ⊓ Y) + S.endSize (X ⊓ Z) := by
  have hd := hx.inf (hy.sup hz)
  have hr := hx.inf hz
  have ht : Tendsto (fun w : ℝ => w+w) atTop atTop := tendsto_id.atTop_add_atTop tendsto_id
  refine le_of_tendsto_of_tendsto (hd.tendsto.comp ht)
    ((hx.inf hy).tendsto.add hr.tendsto) ?_
  obtain ⟨M,hM⟩ := hx.bound
  obtain ⟨B,hB⟩ := hr.bound
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M,eventually_gt_atTop B]
    with w hw hm hb
  have s := Split.make (Eq.refl _) hw hw
  exact (hx.fan_subadd hy hz s).budget (hx.sync s.pos) (hr.sync hw) inf_le_left
    ((hM _ s.pos).trans hm) ((hB _ hw).trans_lt hb)

end Stable

variable {p : Profile}

theorem Horizontal.edge_compare {H : S.Horizontal c} {s : Split w a c}
    {x : Cut (S.T w)} {y : Cut (S.T a)}
    (h : (H.L s).Sends x y) (v : ℝ)
    (o : (H.W s (S.T v)).Onto (S.tri v w p) (S.tri v a p)) :
    dirDist (S.tri v w p) (rc (S.T v) x) - dirDist (S.tri v a p) (rc (S.T v) y)
      ∈ Set.Icc 0 (dim (S.T v) * (cod x - cod y)) := by
  have hs := (H.spect s (S.T v)).rc_sends h
  rw [mul_sub, ← cod_rc, ← cod_rc]
  exact hs.compare o

namespace Stable
variable {X : S.Family} (hx : S.Stable X) (hp : p.Phase S.F)
include hx hp

private theorem joint {t a δ v : ℝ} (hv : 0 < v)
    (s : Split (b+t) a c) (hb : 0 < b) (ht : 0 < t)
    (hx' : t < cod (X (b+t))) (hz : t < cod (X c)) (hδ : 0 < δ) :
    |dirDist (S.tri v b p) (rc (S.T v) (X b)) - size (S.tri v a p)| ≤
      dim (S.T v) * (max (c - t) (size (X b)) - size (X (b+t)) + δ) := by
  obtain ⟨q,hq,he,e,i,H,g,k⟩ :=
    (hx.right s).pad (hx.sync s.pos) (hx.sync s.right) ht hx' hz hδ
  have sum := g.sup k
  rw [sup_idem] at sum
  have c1 := Horizontal.edge_compare sum v (H.onto_tri s hp hv)
  rw [rc_bot, dirDist_bot,cod_bot,S.width s.left] at c1
  have s' := Split.make rfl hb ht
  obtain ⟨H',k'⟩ := Horizontal.slot_kernel s' hq he
  have d := Horizontal.edge_compare ((H'.sends s' (hx.left s')).sup k'.sends) v
    (H'.onto_tri_slot s' hq he k' hv hp)
  rw [sup_bot_eq] at d
  have h := size_mod (X (b+t)) (S.slot (b+t) q)
  rw [abs_sub_le_iff]
  constructor
  · refine (sub_le_sub_right (sub_nonneg.mp d.1) _).trans (c1.2.trans
      (mul_le_mul_of_nonneg_left ?_ (dim_nonneg _)))
    rw [cod,S.width s.pos]
    linarith only [s.eq,h,e,i,le_max_left (c-t) (size (X b))]
  · refine (sub_le_sub_right (sub_nonneg.mp c1.1) _).trans (d.2.trans
      (mul_le_mul_of_nonneg_left ?_ (dim_nonneg _)))
    rw [cod,cod,S.width s.pos,S.width hb]
    linarith only [h,e,i,le_max_right (c-t) (size (X b))]

/-- Edge rank limit, at each fixed first-axis width above moment. -/
theorem edge_limit {v : ℝ} (hv : p.nu < v) :
    Tendsto (fun b => size (S.edge p v (X b))) atTop (𝓝 (S.endSize X * p.nu)) := by
  let F : Filter (ℝ × ℝ) := atTop.curry atTop
  let c := @Prod.fst ℝ ℝ
  let b := @Prod.snd ℝ ℝ
  have cb : Tendsto c F atTop := fun _ h =>
    eventually_curry_iff.mpr (Eventually.mono h fun _ hc => Eventually.of_forall fun _ => hc)
  have bb : Tendsto b F atTop := fun _ h =>
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)
  let g z := size (X (c z)) + (c z)⁻¹
  let t z := c z - g z
  let a z := b z - g z
  have gap : Tendsto g F (𝓝 (S.endSize X)) := by
    simpa using (hx.tendsto.comp cb).add (tendsto_inv_atTop_zero.comp cb)
  have ab : Tendsto a F atTop := by
    simpa only [a,sub_eq_add_neg] using bb.atTop_add gap.neg
  have tb : Tendsto t F atTop := by
    simpa only [t,sub_eq_add_neg] using cb.atTop_add gap.neg
  have close : Tendsto (fun z =>
      dirDist (S.tri v (b z) p) (rc (S.T v) (X (b z))) - size (S.tri v (a z) p)) F (𝓝 0) := by
    have hb := ((gap.max (hx.tendsto.comp bb) |>.sub
      (hx.tendsto.comp (bb.atTop_add_atTop tb))).add (tendsto_inv_atTop_zero.comp cb)).const_mul
        (dim (S.T v))
    rw [max_self,sub_self,add_zero,mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    obtain ⟨M,hM⟩ := hx.bound
    filter_upwards [ab.eventually (eventually_gt_atTop 0), tb.eventually (eventually_gt_atTop 0),
      cb.eventually (eventually_gt_atTop 0), bb.eventually (eventually_gt_atTop (max 0 M))]
      with z ha ht hc h
    obtain ⟨h,h'⟩ := max_lt_iff.mp h
    have s : Split (b z + t z) (a z) (c z) := Split.make (by unfold t a; ring) ha hc
    dsimp only [Function.comp_apply]
    rw [show g z = c z - t z by rw [show t z = c z - g z from rfl,sub_sub_cancel]]
    refine hx.joint hp (hp.nu_nonneg.trans_lt hv) s h ht ?_ ?_ (inv_pos.mpr hc)
    · rw [cod,S.width s.pos]
      linarith only [h',hM _ s.pos]
    · rw [cod,S.width hc]
      exact sub_lt_sub_left (lt_add_of_pos_right _ (inv_pos.mpr hc)) _
  suffices Tendsto (fun z => size (S.edge p v (X (b z)))) F
      (𝓝 (S.endSize X * p.nu)) by
    intro _ u
    obtain ⟨_,g⟩ := (eventually_curry_iff.mp (this u)).exists
    exact g
  have h := S.edge_tendsto hp hv.le
  have h' := (((h.comp bb).sub (h.comp ab)).add (gap.mul_const p.nu)).sub close
  rw [sub_self,zero_add,sub_zero] at h'
  refine h'.congr fun b => ?_
  simp only [Function.comp_apply,dirDist,edge,a]
  ring

end Stable

/-- The triangle over a slot on the first axis. -/
def stripe (S : Stage O) (p f : Profile) (w b : ℝ) :=
  S.tri w b p ⊓ lc (S.slot w f) (S.T b)

/-- Its rank over x, i.e., a kernel on the edge. -/
def corner (S : Stage O) (p f : Profile) (w : ℝ) {b : ℝ} (x : Cut (S.T b)) :=
  size (S.stripe p f w b ⊓ rc (S.T w) x)

section Square

/-- Edge in the quotient by P, represented above P.
In particular the square for two slot cylinders H,V has vertices at
⊥,H,V,H⊔V. The maps are the canonical projections (monotonicity of
this expression gives that edges map into edges). -/
private def vertex {U : Glass O} (T X P : Cut U) :=
  (T ⊔ P) ⊓ (X ⊔ P)

omit [Gigs O] in
/-- Kernel comparison in this commuting square (only the
quotient ambient at the last vertex matters). -/
private lemma square_bound {U : Glass O} (T X H V : Cut U) :
    dirDist (vertex T X V ⊓ (V ⊔ H)) V ≤
      size (T ⊓ H) + dirDist (vertex T X V) ((T ⊓ X) ⊔ V) +
      dirDist (vertex T X H ⊓ (H ⊔ V)) H := by
  let E := T ⊓ X
  let A := vertex T X H
  let B := vertex T X V
  have eh : E ≤ A := inf_le_inf le_sup_left le_sup_left
  -- Split off what doesn't lift (cost: vertical cokernel).
  rw [dirDist_chain_right _ (show V ≤ E ⊔ V from le_sup_right)]
  have d := dirDist_mono_left (show B ⊓ (V ⊔ H) ≤ B from inf_le_left) (E ⊔ V)
  -- Lift the remaining intersection through the vertical.
  let Y := E ⊓ (V ⊔ H)
  have l : dirDist (B ⊓ (V ⊔ H) ⊓ (E ⊔ V)) V ≤ size Y := by
    apply (dirDist_mono_left (inf_le_inf inf_le_right le_rfl) _).trans
    rw [inf_comm,sup_comm E, sup_inf_assoc_of_le _ le_sup_left,sup_dirDist_left]
    exact dirDist_le_size ..
  have k : size (Y ⊓ H) ≤ size (T ⊓ H) :=
    size_mono (inf_le_inf (inf_le_left.trans inf_le_left) le_rfl)
  -- The horizontal image lies in the second vertical kernel.
  have i : dirDist Y H ≤ dirDist (A ⊓ (H ⊔ V)) H := by
    rw [sup_comm H]
    exact dirDist_mono_left (inf_le_inf eh le_rfl) H
  rw [dirDist] at i
  linarith only [d,l,k,i]

variable {f g : Profile}
variable (hp : p.Phase S.F) (hf : f.Phase S.F)
include hp hf

theorem stripe_size (s : Split w a f.mu) (hb : 0 < b) :
    size (S.stripe p f w b) = size (S.tri w b p) - size (S.tri a b p) := by
  obtain ⟨H,h⟩ := Horizontal.slot_kernel s hf rfl
  have e := ((H.spect s _).rc_kernel h).kernel_img (swap (S.tri w b p))
  rw [← swap_lc, dirDist_swap, S.swap_tri w b hp, (H.onto_tri_slot s hf rfl h hb hp.transpose).img,
    ← S.swap_tri a b hp, size_swap, dirDist] at e
  rw [stripe,e,sub_sub_cancel]

theorem stripe_limit (s : Split w a f.mu) (ha : p.nu ≤ a) :
    Tendsto (fun b => size (S.stripe p f w b)) atTop
      (𝓝 (S.edgeNum w p - S.edgeNum a p)) := by
  have l := (S.edge_tendsto hp (ha.trans s.le)).sub (S.edge_tendsto hp ha)
  exact l.congr' ((eventually_gt_atTop 0).mono fun b hb =>
    (sub_sub_sub_cancel_right ..).trans (stripe_size hp hf s hb).symm)

variable (hg : g.Phase S.F) (hd : f ⊓ g = 0)
include hg hd

private lemma leg (s : Split w a f.mu) (hb : 0 < b) (x : Cut (S.T b)) :
    let P := lc (S.slot w f) (S.T b)
    let Q := lc (S.slot w g) (S.T b)
    let A := vertex (S.tri w b p) (rc _ x) P
    dirDist A P = size (S.edge p a x) ∧
      dirDist (A ⊓ (P ⊔ Q)) P = S.corner p g a x := by
  intro P Q A
  obtain ⟨H,h⟩ := Horizontal.slot_kernel s hf rfl
  let L := H.W s (S.T b)
  have sp := H.spect s (S.T b)
  have j := sp.rc_back (H.joint_slot s hf hg rfl h hd)
  have k := sp.rc_kernel h
  have bp : L.Back (swap P) ⊥ := by simpa [P] using k
  have bj : L.Back (swap (P ⊔ Q)) (swap (lc (S.slot a g) (S.T b))) := by
    simpa [P,Q] using j
  have z : L.Back (swap A) (swap (S.edge p a x)) := by
    simp only [A,P,vertex,edge,swap_inf,swap_sup,S.swap_tri _ _ hp,swap_rc,swap_lc]
    exact (H.back_tri s hf rfl h hb hp.transpose).inf ((sp.lc_onto x).back k)
  constructor
  · simpa using z.dr bp
  · rw [corner,stripe,inf_right_comm]
    exact (dirDist_swap ..).symm.trans (by
      rw [swap_inf,(z.inf bj).dr bp, dirDist_bot, ← swap_inf, size_swap]
      rfl)

theorem square {v : ℝ} (s : Split w a f.mu) (t : Split w v g.mu) (hb : 0 < b)
    (x : Cut (S.T b)) :
    S.corner p f v x ≤ size (S.stripe p f w b) +
      (size (S.edge p v x) - size (S.edge p w x) + S.corner p g w x) +
      S.corner p g a x := by
  have horiz := leg hp hf hg hd s hb x
  have vert := leg hp hg hf (by rwa [inf_comm]) t hb x
  rw [← vert.2,← horiz.2]
  refine (square_bound ..).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  -- Cokernel rank from kernel and net edge difference.
  let E := S.edge p w x
  let V := lc (S.slot w g) (S.T b)
  let B := vertex (S.tri w b p) (rc _ x) V
  have l : E ≤ B := inf_le_inf le_sup_left le_sup_left
  have h := vert.1
  rw [dirDist_chain_left l, dirDist.eq_def E] at h
  change _ ≤ size (S.edge p v x) - size E + _
  rw [← h,corner,stripe,inf_right_comm]
  exact le_of_eq (by unfold E edge; ring)

end Square
end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
