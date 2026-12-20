module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Column
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Freeze
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Operations

/-!
# Rich sets suffice to detect discrepancy

Any family of cuts at points satisfying:
* preserved by wall actions,
* preserved **with equality** by restrictions,
* lengths o(empty-face capacity) cofinally at large widths,
  uniformly at all points,

must vanish. (Use doubling and the half-wall kernel lemma.)

Apply this on a frozen grid in the first kind. Under soundness
(orthogonal fullness and cofinality), the column errors satisfy these
conditions. Thus they vanish. As a result it suffices to test paths on
a product of rich sets.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k}
  {F G H P Q : Face} {A B : HMat ℕ} {c d : Bool}

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {x : C.El} {m : ℝ}

namespace Grid

/-! ## Vanishing -/

variable {s : Shape k} {E : HMat ℕ → Face → C.Cut}

structure Ghost [C.Length] (W : Grid T C) (s : Shape k) (E : HMat ℕ → Face → C.Cut) : Prop where
  le {A : HMat ℕ} {F : Face} :
    s.Valid false A → s.Point F → E A F ≤ (W.X F A).full
  wall {A : HMat ℕ} {F : Face} {p : Wall ℤ} :
    s.Valid false A → s.Point F → s.Step false p →
    (W.d F p A).map (E A F) ≤ E (A+p.wt) F
  res {A : HMat ℕ} {F G : Face} :
    s.Valid false A → s.Point F → s.Point G → G.Refines F →
    (W.res F G A).map (E A F) = E A G
  small : ∀ ε > (0 : ℝ), ∃ B, s.Valid false B ∧
    ∀ ⦃A F⦄, s.Valid false A → B ≤ A → s.Point F → len (E A F) ≤ ε * s.cap ∅ A

variable [Ambient C]

/-- Image rank larger if kernel smaller. -/
theorem len_map_cmp {a b : C.Arr} {U : C.Cut} (ua : U ≤ a.src.full) (ub : U ≤ b.src.full)
    (k : b.ker ≤ a.ker) :
    len (a.map U) ≤ len (b.map U) := by
  rw [← add_le_add_iff_right (len (U ⊓ b.ker)), b.len_map_add ub, ← a.len_map_add ua]
  exact add_le_add le_rfl (len_mono (inf_le_inf le_rfl k))

namespace Ghost

variable (gh : W.Ghost s E) (g : W.IsGrid s false m)
include gh g

theorem le_wall (ha : s.Valid false A) (hf : s.Point F) {p : Wall ℤ} (hm : p ∈ F) :
    len (E A F) ≤ len (E (A+p.wt) F) := by
  have hs := hf.face.step' hm
  let q := { p with j := p.j+1 }
  have ht : s.Step false q := ⟨hs.ray, hs.scalar, hs.nonneg⟩
  have iso := g.alt hf.node ha hs hm ht ⟨rfl, by simp [q]⟩
  rw [← iso.mono.len_map (by rw [((g.wall hf.node).on ha ht).src]; exact gh.le ha hf)]
  exact len_mono (gh.wall ha hf ht)

variable [HMat.RegionTheory]

theorem double (ha : s.Valid false A) (hf : s.Point F) {p : Wall ℤ} (d : F.Double p G) :
    2 * len (E A F) ≤ len (E (A+p.wt) G) := by
  have hg := d.point hf
  have hs := hf.face.step' d.mem
  have hb := ha.add hs.valid_wt
  have rb := g.res_on hg.node hf.node d.refines hb
  rw [two_mul, ← (W.res G F (A+p.wt)).len_map_add (U := E (A+p.wt) G) (rb.src.symm ▸ gh.le hb hg),
    gh.res hb hg hf d.refines]
  refine add_le_add (gh.le_wall g ha hf d.mem) ?_
  have ra := g.res_on hg.node hf.node d.refines ha
  have on := (g.wall hg.node).on ha hs
  rw [← gh.res ha hg hf d.refines]
  apply le_trans (len_map_cmp (by rw [ra.src]; exact gh.le ha hg)
    (by rw [on.src]; exact gh.le ha hg) (g.ker_double d hf ha))
  refine len_mono (le_inf (gh.wall ha hg hs) ?_)
  rintro _ ⟨x,-,rfl⟩
  refine Arr.mem_ker.mpr ⟨by rw [rb.src]; exact on.apply_mem _, ?_⟩
  rw [← Arr.comp_apply, g.res_d hg.node hf.node d.refines ha hs,
    g.mem hf.node ha hs d.mem]
  rfl

theorem doubles (ha : s.Valid false A) (hf : s.Point F) (d : F.Doubles G) :
    ∃ B, s.Valid false B ∧ G.cost - B = F.cost - A ∧
      len (E A F) / s.cap F 0 ≤ len (E B G) / s.cap G 0 := by
  refine d.induction ⟨_,ha,rfl,le_rfl⟩ ?_
  rintro H p P d₀ d₁ ⟨B,hb,e,t⟩
  have hh := d₀.point hf
  have hs := hh.face.step' d₁.mem
  refine ⟨_, hb.add hs.valid_wt, by rw [d₁.cost, add_sub_add_right_eq_sub,e], t.trans ?_⟩
  rw [d₁.cap hh.face, ← mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (gh.double g hb hh d₁)
    (mul_nonneg (by norm_num) (hh.cap_pos _).le)

theorem vanish_large (ha : s.Valid false A) (hf : s.Point F) (h : A ≤ F.cost) :
    E A F = ⊥ := by
  suffices len (E A F) / s.cap F 0 ≤ 0 by
    rw [div_le_iff₀ (hf.cap_pos _), zero_mul] at this
    exact Cut.len_eq_zero.mp (this.antisymm (Cut.len_nonneg _))
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨P,hp,hε⟩ := gh.small ε he
  obtain ⟨G,d,hg⟩ := hf.exists_doubles (hp.add (hf.face.valid_cost.sub ha))
  obtain ⟨B,hb,e,t⟩ := gh.doubles g ha hf d
  have pt := d.point hf
  have pb : P ≤ B := by
    rw [← add_le_add_iff_right (G.cost-B), add_sub_cancel, e]
    exact hg
  have bg : B ≤ G.cost := sub_nonneg.mp (e.symm ▸ sub_nonneg.mpr h)
  refine t.trans ((div_le_iff₀ (pt.cap_pos _)).mpr ((hε hb pb pt).trans ?_))
  rw [← pt.cap_cost (Finset.empty_subset _)]
  exact mul_le_mul_of_nonneg_left (s.face_empty.cap_mono bg) he.le

theorem vanish (ha : s.Valid false A) (hf : s.Point F) : E A F = ⊥ := by
  obtain ⟨G,d,h⟩ := hf.exists_doubles ha
  rw [← gh.res ha (d.point hf) hf d.refines, gh.vanish_large g ha (d.point hf) h, Arr.map_bot]

end Ghost

/-! ## Applying to column errors -/

local notation "D" => L.shape.part c
local notation "D'" => L.shape.part (!c)
local notation "I₀" => Shape.I (L.shape.part c)
local notation "I₁" => Shape.I (L.shape.part (!c))
local notation "Y₀" => L.axis (!c)

variable [T.Laws] [SectionsTheory] [HMat.RegionTheory]

namespace Sound

variable (g : W.Sound L)
include g

/-- The absolute volume defect is small cofinally in one kind. -/
theorem column_small {ε : ℝ} (he : 0 < ε) :
    ∃ B, (L.shape.part c).Valid false B ∧
      ∀ ⦃A⦄, (L.shape.part c).Valid false A → B ≤ A →
        W.massAt L * (L.shape.part c).cap ∅ A -
            W.vol L.shape ∅ (A+(L.shape.part (!c)).I) ≤
          ε * (L.shape.part c).cap ∅ A := by
  rcases (W.massAt_nonneg L).eq_or_lt with e|pos
  · refine ⟨_, (Shape.valid_self _ false), fun A _ _ => ?_⟩
    rw [← e, zero_mul]
    exact (sub_nonpos.mpr (W.vol_nonneg ..)).trans
      (mul_nonneg he.le ((Shape.face_empty _).cap_nonneg _))
  obtain ⟨B,hb,hp,hk,r⟩ := g.cofinal pos c L.valid_width L.shape.face_empty.cap_self_pos
    (ε / W.massAt L) (div_pos he pos)
  refine ⟨_, hb.onSet c, fun A ha le => ?_⟩
  have hBA : B ≤ A + I₁ := by
    nth_rw 1 [← hb.add_onSet c]
    rw [hk]
    exact add_le_add le le_rfl
  have r' := r.trans (g.ratio_mono L.shape.face_empty hb
    (ha.add_parts ((D').valid_self _)) (.of_le hBA))
  have pos' := hp.trans_le (L.shape.face_empty.cap_mono hBA)
  rw [ratio, le_div_iff₀ (mul_pos pos pos'), ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ pos.ne',
    ha.cap_empty_parts ((D').valid_self false), (D').cap_empty_self, mul_one, sub_mul] at r'
  exact sub_le_comm.mp r'

theorem ghost_column {M : Face → Prop} (e : W.ColumnErrors L Q c M E) :
    (W.freeze Q I₁).Ghost (D) E where
  le ha hf := by
    rw [freeze_X, Finset.union_comm, add_comm]
    exact e.le ha hf
  wall ha hf hs := by
    rw [freeze_d, Finset.union_comm, add_comm I₁]
    exact e.wall ha hf hs
  res ha hf hg r := by
    rw [freeze_res, Finset.union_comm Q, Finset.union_comm Q, add_comm]
    exact e.res ha hf hg r
  small ε he := by
    obtain ⟨_,hb,t⟩ := g.column_small (c := c) he
    exact ⟨_,hb,fun _ _ ha le hf =>
      (le_sub_iff_add_le.mpr (e.len ha hf)).trans (t ha le)⟩

theorem extend_rich {M} (rich : (D).Rich M) (q : (D').Point Q)
    (h : ∀ ⦃F⦄, M F → W.path L c (F ∪ Q) x = W.path L (!c) (F ∪ Q) x)
    (hf : (D).Point F) :
    W.path L c (F ∪ Q) x = W.path L (!c) (F ∪ Q) x := by
  have alt : W.IsGrid (D'+D) false (W.massAt L) := by
    rw [add_comm, Shape.part_add_part_not]
    exact g.toIsGrid
  obtain ⟨E,e⟩ := g.bar.exists_column q rich
  have van := (g.ghost_column e).vanish
    (alt.freeze (L.shape.apart_parts c).symm q ((D').valid_self false)) ((D).valid_self false) hf
  have seed := e.seed h hf
  rwa [van, Cut.mem_bot, sub_eq_zero] at seed

/-- Product of two rich sets suffices for the path agreement test. -/
public theorem mem_cut_of_rich {M N}
    (m : (L.shape.part false).Rich M) (n : (L.shape.part true).Rich N)
    (hx : x ∈ (W.anchorOb L).full)
    (h : ∀ ⦃F G⦄, M F → N G → W.path L false (F ∪ G) x = W.path L true (F ∪ G) x) :
    x ∈ W.sectionCut L := by
  apply g.bar.mem_cut hx
  intro F hf
  rw [← k.facePart_union_facePart false F]
  refine g.extend_rich m (hf.part true) (fun G hg => ?_) (hf.part false)
  rw [Finset.union_comm]
  exact (g.extend_rich n (m.point hg)
    (fun _ hq => by rw [Finset.union_comm]; exact (h hg hq).symm) (hf.part true)).symm

end Sound
end Grid

/-! ## Rectangle theorem -/

namespace Shape

variable [HMat.RegionTheory]

theorem exists_high {s : Shape k} (ha : s.Valid false A) : ∃ F, s.Point F ∧ A ≤ F.cost := by
  obtain ⟨_,hp,_⟩ := s.exists_point
  obtain ⟨_,d,le⟩ := hp.exists_doubles ha
  exact ⟨_,d.point hp,le⟩

theorem Apart.rich {s t : Shape k} (h : s.Apart t) :
    (s+t).Rich (fun F => ∃ P Q, s.Point P ∧ t.Point Q ∧ F = P ∪ Q) where
  point := by
    rintro _ ⟨_,_,hp,hq,rfl⟩
    exact h.point hp hq
  large ha := by
    obtain ⟨r, _, le⟩ := HMat.exists_le_rat_smul_of_rowLE (s+t).nonneg ha.rowLE
    obtain ⟨_,hp,lep⟩ := exists_high ((s.valid_self false).rat_smul r)
    obtain ⟨_,hq,leq⟩ := exists_high ((t.valid_self false).rat_smul r)
    exact ⟨_, ⟨_,_,hp,hq,rfl⟩, le.trans (by
      rw [I_add, smul_add, Face.cost_union (h.disjoint hp.face hq.face)]
      exact add_le_add lep leq)⟩

end Shape

namespace Grid

variable [Ambient C] [T.Laws] [HMat.RegionTheory] [SectionsTheory]

/-- Full section cut is intersection of left and right section cuts. -/
public theorem Sound.cut_rectangle (g : W.Sound (L+R)) :
    W.sectionCut (L+R) = (W.after R).sectionCut L ⊓ (W.after L).sectionCut R := by
  apply le_antisymm (le_inf g.bar.cut_after_left g.bar.cut_after)
  rintro x ⟨xl,xr⟩
  have rich := fun c => (g.bar.apart.part c).rich
  simp only [← Shape.part_add, ← Slot.shape_add] at rich
  refine g.mem_cut_of_rich (rich false) (rich true) (g.after.cut_le g.ind.right xr) ?_
  rintro _ _ ⟨_,_,lp,rp,rfl⟩ ⟨_,_,lq,rq,rfl⟩
  rw [Finset.union_union_union_comm]
  exact g.bar.path_split_agree xl xr (lp.parts lq) (rp.parts rq) _ _

public theorem Runs.split_lower (g : W.Runs (L+R)) :
    W.response L R + W.response R L - 1 ≤ W.dens (L+R) := by
  have r := g.after
  have l := g.flip.after
  rw [response, response, dens, dens, dens, massAt_after, massAt_after, add_comm R L,
    ← l.cut_len l.ind, ← r.cut_len r.ind, ← g.cut_len g.ind, ← add_div,
    ← len_val, ← g.cut_rectangle, add_div, add_sub_assoc, add_le_iff_nonpos_right,
    sub_nonpos, div_le_one g.pos]
  apply len_mono
  refine sup_le ?_ (r.cut_le r.ind)
  rw [add_comm L R]
  exact l.cut_le l.ind

end Grid

end OAI.NumberTheory.BSD.RADCOM.C05
