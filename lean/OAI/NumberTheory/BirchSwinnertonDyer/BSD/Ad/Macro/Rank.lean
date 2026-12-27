module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Clip

/-! Rank on subgroups of a finite label family. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
abbrev Subwire.map (H : Subwire X) (f : Wire X Y) : Subwire Y :=
  fun i => (H i).map (f i)

abbrev Subwire.comap (K : Subwire Y) (f : Wire X Y) : Subwire X :=
  fun i => (K i).comap (f i)

abbrev Subwire.prod (H : Subwire X) (K : Subwire Y) : Subwire (Pair X Y) :=
  fun i => (H i).prod (K i)

namespace Obj

/-- Rank in the caps [a,b], in macro nats. -/
@[expose] def rank (x : e.Obj X) (a b : ℝ) (H : Subwire X) : Dim e.u :=
  (x.ins H.inc).size a b

variable {x y : e.Obj X} {a b : ℝ} {H K : Subwire X}

lemma rank_quot (x : e.Obj X) (a b : ℝ) (H : Subwire X) :
    x.rank a b H = x.size a b - (x.out H.quo).size a b :=
  eq_sub_of_add_eq (x.size_ses H.ses a b)

lemma rank_range (x : e.Obj X) (a b : ℝ) {j : Wire Y X} (hj : e.Inj j) :
    x.rank a b j.range = (x.ins j).size a b := by
  rw [rank_quot, ← x.size_ses hj.ses, add_sub_cancel_right]

lemma rank_ker (x : e.Obj X) (a b : ℝ) {q : Wire X Y} (hq : e.Surj q) :
    x.rank a b q.ker = x.size a b - (x.out q).size a b :=
  eq_sub_of_add_eq (x.size_ses hq.ses a b)

lemma rank_congr (x : e.Obj X) (a b : ℝ) (h : ∀ᶠ i in e.filter, H i = K i) :
    x.rank a b H = x.rank a b K := by
  have s : e.SES H.inc K.quo :=
    ⟨H.ses.inj,K.ses.surj,by
      filter_upwards [h] with i hi
      intro v
      rw [Subwire.quo_apply, QuotientAddGroup.eq_zero_iff, ← hi]
      exact ⟨fun m => ⟨⟨v,m⟩,rfl⟩, by rintro ⟨w,rfl⟩; exact w.2⟩⟩
  rw [rank_quot x _ _ K]
  exact eq_sub_of_add_eq (x.size_ses s a b)

@[simp] lemma rank_bot (x : e.Obj X) (a b : ℝ) : x.rank a b ⊥ = 0 := by
  have hz : (Wire.id X).ker = ⊥ := by ext; rfl
  rw [← hz, rank_ker x _ _ e.surj_id, out_id, sub_self]

@[simp] lemma rank_top (x : e.Obj X) (a b : ℝ) : x.rank a b ⊤ = x.size a b := by
  have hz : (Wire.id X).range = ⊤ := by
    funext i
    exact top_unique (fun v _ => ⟨v,rfl⟩)
  rw [← hz, rank_range x _ _ e.inj_id, ins_id]

lemma rank_mono (hab : a ≤ b) (hxy : x ≤ y) (H : Subwire X) :
    x.rank a b H ≤ y.rank a b H :=
  size_mono hab (ins_mono H.ses.inj hxy)

lemma rank_submodular (x y : e.Obj X) (hab : a ≤ b) (H : Subwire X) :
    (x ⊔ y).rank a b H + (x ⊓ y).rank a b H ≤ x.rank a b H + y.rank a b H := by
  unfold rank
  rw [ins_sup _ _ H.ses.inj, ← size_valuation (x.ins _) (y.ins _)]
  exact add_le_add le_rfl (size_mono hab
    (le_inf (ins_mono H.ses.inj inf_le_left) (ins_mono H.ses.inj inf_le_right)))

lemma rank_small (x : e.Obj X) (a b : ℝ) (H : Subwire X) (h : (e.span X).Small) :
    (x.rank a b H).Small :=
  size_small _ _ _ (h.of_nonneg_le (e.span_nonneg _) (ins_focus H.ses.inj).span_le)

lemma rank_ins (x : e.Obj X) (a b : ℝ) {j : Wire Y X} (hj : e.Inj j) (T : Subwire Y) :
    (x.ins j).rank a b T = x.rank a b (T.map j) := by
  have r : (j.comp T.inc).range = T.map j := by
    ext i v
    exact ⟨by rintro ⟨w,rfl⟩; exact ⟨_,w.2,rfl⟩,
      by rintro ⟨w,m,rfl⟩; exact ⟨⟨_,m⟩,rfl⟩⟩
  rw [← r, rank_range x a b (hj.comp T.ses.inj), ins_comp _ T.ses.inj hj, rank]

lemma rank_out (x : e.Obj X) (a b : ℝ) {q : Wire X Y} (hq : e.Surj q) (T : Subwire Y) :
    (x.out q).rank a b T = x.rank a b (T.comap q) - x.rank a b q.ker := by
  have r : (T.quo.comp q).ker = T.comap q := by
    ext i v
    exact QuotientAddGroup.eq_zero_iff _
  rw [rank_quot, ← r, rank_ker x _ _ (T.ses.surj.comp hq),
      rank_ker x _ _ hq, out_comp _ hq T.ses.surj]
  abel

lemma rank_out_map (x : e.Obj X) (a b : ℝ) {q : Wire X Y} (hq : e.Surj q) (H : Subwire X) :
    (x.out q).rank a b (H.map q) = x.rank a b (H ⊔ q.ker) - x.rank a b q.ker := by
  rw [rank_out x _ _ hq, show (H.map q).comap q = H ⊔ q.ker from
    funext fun i => AddSubgroup.comap_map_eq ..]

omit [∀ i, Finite (X i)] in
lemma ker_quo (H : Subwire X) : H.quo.ker = H := by
  ext i v; exact QuotientAddGroup.eq_zero_iff _

lemma rank_layer (x : e.Obj X) (a b : ℝ) (h : ∀ᶠ i in e.filter, H i ≤ K i) :
    (x.out H.quo).rank a b (K.map H.quo) = x.rank a b K - x.rank a b H := by
  rw [rank_out_map _ _ _ H.ses.surj, ker_quo,
    rank_congr (H := K ⊔ H) x a b (K := K) (h.mono fun _ hi => sup_eq_left.mpr hi)]

lemma rank_inc (hab : a ≤ b) (hxy : x ≤ y) (h : ∀ᶠ i in e.filter, H i ≤ K i) :
    x.rank a b K - x.rank a b H ≤ y.rank a b K - y.rank a b H := by
  rw [← rank_layer _ _ _ h, ← rank_layer _ _ _ h]
  exact rank_mono hab (out_mono H.ses.surj hxy) _

lemma rank_anchor (H : Subwire X) (hab : a < b) :
    (e.anchor X b).rank a b H = e.span H.Sub := by
  rw [rank, anchor_ins H.ses.inj, size_anchor_hi hab]

namespace Caps

lemma rank_nonneg (hx : x.Caps a b) (H : Subwire X) : 0 ≤ x.rank a b H :=
  (hx.ins H.ses.inj).size_nonneg

lemma rank_le (hx : x.Caps a b) (H : Subwire X) : x.rank a b H ≤ e.span H.Sub :=
  (hx.ins H.ses.inj).size_le

lemma rank_mono_ev (hx : x.Caps a b) (h : ∀ᶠ i in e.filter, H i ≤ K i) :
    x.rank a b H ≤ x.rank a b K := by
  rw [← sub_nonneg, ← rank_layer _ _ _ h]
  exact (hx.out H.ses.surj).rank_nonneg _

lemma rank_mono (hx : x.Caps a b) (h : H ≤ K) : x.rank a b H ≤ x.rank a b K :=
  hx.rank_mono_ev (Eventually.of_forall h)

lemma rank_inc_le (hx : x.Caps a b) (h : ∀ᶠ i in e.filter, H i ≤ K i) :
    x.rank a b K - x.rank a b H ≤ e.span K.Sub - e.span H.Sub := by
  rw [← rank_layer _ _ _ h]
  have m := (e.anchor X 1).rank_layer 0 1 h
  rw [anchor_out H.ses.surj, rank_anchor _ zero_lt_one,
      rank_anchor _ zero_lt_one, rank_anchor _ zero_lt_one] at m
  rw [← m]
  exact (hx.out H.ses.surj).rank_le _

end Caps

variable {f : Wire X Y} {u : e.Obj Y}

lemma Arrow.size (hf : e.Surj f) (h : x.Arrow f u) (hx : x.Caps a b) :
    u.size a b ≤ x.size a b := by
  have hi := size_mono hx.le ((le_out hf).mpr h)
  rw [← x.size_ses hf.ses]
  exact hi.trans (le_add_of_nonneg_left (hx.ins hf.ses.inj).size_nonneg)

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
private def mapWire (H : Subwire X) (f : Wire X Y) :
    Wire H.Sub (H.map f).Sub := fun i =>
  ((f i).comp (H.inc i)).codRestrict _ (fun v => ⟨_,v.2,rfl⟩)

/-- Restricted image rank cannot exceed the rank left after removing
the restricted kernel. -/
lemma Arrow.rank_image (h : x.Arrow f u) (hab : a ≤ b) (H : Subwire X) :
    u.rank a b (H.map f) ≤ x.rank a b H - x.rank a b (H ⊓ f.ker) := by
  let g := mapWire H f
  have hg : e.Surj g := Eventually.of_forall fun i => by
    intro v
    obtain ⟨w,m,e⟩ := v.2
    exact ⟨⟨w,m⟩, Subtype.ext e⟩
  have le : u.ins (H.map f).inc ≤ (x.ins H.inc).out g :=
    (le_out hg).mpr ((to_ins (H.map f).ses.inj).mpr (h.comp (arrow_ins x H.ses.inj)))
  have k : g.ker.map H.inc = H ⊓ f.ker := by
    ext i v
    constructor
    · rintro ⟨w,z,rfl⟩
      exact ⟨w.2, congrArg Subtype.val (show g i w = 0 from z)⟩
    · rintro ⟨m,z⟩
      exact ⟨⟨v,m⟩, Subtype.ext z, rfl⟩
  rw [← k, ← rank_ins x _ _ H.ses.inj, rank_ker _ _ _ hg, rank, rank,
    sub_sub_cancel]
  exact size_mono hab le

lemma rank_submodular_sub (x : e.Obj X) (hab : a ≤ b) (H K : Subwire X) :
    x.rank a b (H ⊔ K) + x.rank a b (H ⊓ K) ≤ x.rank a b H + x.rank a b K := by
  have h := (x.arrow_out K.ses.surj).rank_image hab H
  rw [rank_out_map _ _ _ K.ses.surj, ker_quo] at h
  dlinarith [h]

/-- A more flexible increment inequality. -/
lemma Arrow.rank_over (h : x.Arrow f u) (hx : x.Caps a b) (T : Subwire Y)
    (hK : ∀ᶠ i in e.filter, H i ≤ K i)
    (hT : ∀ᶠ i in e.filter, (H i).map (f i) ≤ T i) :
    u.rank a b (K.map f ⊔ T) - u.rank a b T ≤ x.rank a b K - x.rank a b H := by
  have m := ((u.arrow_out T.ses.surj).comp h).rank_image hx.le K
  have e : K.map (T.quo.comp f) = (K.map f).map T.quo :=
    funext fun _ => (AddSubgroup.map_map ..).symm
  rw [e, rank_out_map _ _ _ T.ses.surj, ker_quo] at m
  refine m.trans (sub_le_sub le_rfl (hx.rank_mono_ev ?_))
  filter_upwards [hK,hT] with i hi ht
  intro v hv
  exact ⟨hi hv, (QuotientAddGroup.eq_zero_iff (f i v)).mpr (ht ⟨v,hv,rfl⟩)⟩

lemma Arrow.rank_inc (h : x.Arrow f u) (hx : x.Caps a b)
    (hk : ∀ᶠ i in e.filter, H i ≤ K i) :
    u.rank a b (K.map f) - u.rank a b (H.map f) ≤ x.rank a b K - x.rank a b H := by
  have r : u.rank a b (K.map f ⊔ H.map f) = u.rank a b (K.map f) :=
    rank_congr _ _ _ (hk.mono fun _ hi => sup_eq_left.mpr (AddSubgroup.map_mono hi))
  rw [← r]
  exact h.rank_over hx _ hk (Eventually.of_forall fun _ => le_rfl)

/-- Rank under relabeling. -/
lemma rank_bij (x : e.Obj X) (hf : e.Bij f) (a b : ℝ) (H : Subwire X) :
    (x.out f).rank a b (H.map f) = x.rank a b H := by
  rw [rank_out_map x _ _ hf.surj]
  have k : ∀ᶠ i in e.filter, f.ker i = ⊥ := by
    filter_upwards [hf.inj] with i hi
    ext v
    exact (show (f i v = 0) ↔ (v = 0) by rw [← hi.eq_iff (a := v) (b := 0),map_zero])
  have hz : x.rank a b f.ker = 0 :=
    (x.rank_congr (K := ⊥) a b k).trans (rank_bot ..)
  rw [hz,sub_zero]
  exact rank_congr _ _ _ (k.mono fun _ hi => sup_eq_left.mpr (hi.trans_le bot_le))

variable {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)]

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] [∀ i, Finite (Z i)] [∀ i, Finite (V i)] in
lemma inj_prod {g : Wire Z V} (hf : e.Inj f) (hg : e.Inj g) : e.Inj (f.prod g) :=
  (hf.and hg).mono fun _ hi _ _ k =>
    Prod.ext (hi.1 (congrArg Prod.fst k)) (hi.2 (congrArg Prod.snd k))

lemma ins_tensor (u : e.Obj Y) (v : e.Obj V) {g : Wire Z V}
    (hf : e.Inj f) (hg : e.Inj g) :
    (u.tensor v).ins (f.prod g) = (u.ins f).tensor (v.ins g) := by
  apply eq_of_forall_ge_iff
  intro p
  rw [ins_le (inj_prod hf hg), to_tensor, ← arrow_id, to_tensor, to_ins hf, to_ins hg]
  rfl

lemma rank_tensor (x : e.Obj X) (u : e.Obj Y) (a b : ℝ) (H : Subwire X) (T : Subwire Y) :
    (x.tensor u).rank a b (H.prod T) = x.rank a b H + u.rank a b T := by
  have r : (H.inc.prod T.inc).range = H.prod T := by
    ext i p
    exact ⟨by rintro ⟨⟨v,w⟩,rfl⟩; exact ⟨v.2,w.2⟩,
      fun h => ⟨(⟨_,h.1⟩,⟨_,h.2⟩),rfl⟩⟩
  rw [← r, rank_range _ _ _ (inj_prod H.ses.inj T.ses.inj),
    ins_tensor _ _ H.ses.inj T.ses.inj, size_tensor, rank, rank]

/-- Uniform bound on rank change, without order hypothesis. -/
lemma rank_change (x y : e.Obj X) (hab : a ≤ b) (H : Subwire X) :
    x.rank a b H - y.rank a b H ≤ (b-a)⁻¹ • x.D y := by
  rw [rank,rank,size_sub]
  apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr hab))
  exact (show (x.ins H.inc).len - (y.ins H.inc).len ≤ (x.ins H.inc).D (y.ins H.inc)
      by rw [← D_sub]; exact sub_le_self _ (D_nonneg ..)).trans
    ((ins_focus H.ses.inj).D_le x y)

/-- Masking by a join which does not increase rank on K will preserve
all ranks on subgroups of K. -/
lemma rank_sup_stable {z : e.Obj X} (hab : a ≤ b)
    (hx : z ≤ x) (hy : z ≤ y)
    (k : y.rank a b K = z.rank a b K)
    (hk : ∀ᶠ i in e.filter, H i ≤ K i) :
    (x ⊔ y).rank a b H = x.rank a b H := by
  dlinarith [rank_submodular x y hab K, rank_inc hab (show x ≤ x ⊔ y from le_sup_left) hk,
    rank_mono hab (show x ≤ x ⊔ y from le_sup_left) H, rank_mono hab (le_inf hx hy) K,k]

/-- Dual: preserve corank on supergroups. -/
lemma corank_inf_stable {z : e.Obj X} (hab : a ≤ b)
    (hx : x ≤ z) (hy : y ≤ z)
    (h : y.size a b - y.rank a b H = z.size a b - z.rank a b H)
    (hk : ∀ᶠ i in e.filter, H i ≤ K i) :
    (x ⊓ y).size a b - (x ⊓ y).rank a b K = x.size a b - x.rank a b K := by
  have mono (L : Subwire X) {u v : e.Obj X} (le : u ≤ v) :
      u.size a b - u.rank a b L ≤ v.size a b - v.rank a b L := by
    rw [rank_quot u, rank_quot v, sub_sub_cancel, sub_sub_cancel]
    exact size_mono hab (out_mono L.ses.surj le)
  have lo : x ⊓ y ≤ x := inf_le_left
  dlinarith [mono K lo, rank_inc hab lo hk, mono H (sup_le hx hy), h,
    size_valuation x y a b, rank_submodular x y hab H]

end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
