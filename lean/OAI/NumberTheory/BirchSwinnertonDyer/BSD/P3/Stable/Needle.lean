module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Folio.Card
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch

/-!
# The slot cube at the test root

Input data inside linear arithmetic (`Raw`); we don't need any
Galois twists here. Read this cube entirely inside one sufficiently
large cabin. Regularity, insertion reduction, concentration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Raw

/-- A pivot cube with clearance. -/
structure Needle {C : Context} (D : Sheet C) (J : Finset ℝ) (M : FAb) where
  a : Subsets J → Spokes
  mono : Monotone a
  valid (s) : Valid C (a s)
  r : ℝ
  w : Spoke
  star_root (s) : (a s).root = r
  leaves (s) : (a s).face.erase (a s).root = s.val
  seam (s i) : i ∈ s.val → (a s).spoke i = w
  u : ℝ
  width (i) : i ∈ J → D.width i = u
  pos : 0 < u
  thin : u ≤ w.mass
  o : Cabin.Ceiling
  high (s) : (D.wide (a s) M).High o
  solvent : J.card * w.nu ≤ D.width r + Wide.deg o

namespace Needle
variable {C : Context} {D : Sheet C} {J : Finset ℝ} {M : FAb}
    (N : Needle D J M)

def bill : ℝ :=
  (D.width N.r + Wide.deg N.o - J.card * N.w.nu) * (N.w.mass - N.u)^J.card +
    J.card * N.w.profile.energy * (N.w.mass - N.u)^(J.card-1)

abbrev full : Subsets J := ⟨J, Finset.Subset.refl J⟩

lemma fresh : N.r ∉ J := by
  change N.r ∉ (full : Subsets J).val
  rw [← N.leaves, N.star_root]
  simp

variable (b : Cabin C)

def position : b.T :=
  b.rect D + Twist.unary (b.axis N.r) (Pole.uniform N.o)

def cut (i : ℝ) : Cut b.T :=
  seamCut (b.axis i) (b.axis N.r) ⟨N.w.seam,N.w.seam_nonneg⟩

abbrev shelf (s : Subsets J) : Folio b.T :=
  b.upper D (N.a s) N.o

lemma cuts (s) :
    (N.shelf b s).ps = s.val.toList.map (N.cut b) := by
  change b.spokes _ = _
  rw [Cabin.spokes, N.leaves]
  refine List.map_congr_left fun i hi => ?_
  simp [Cabin.seam, cut, N.star_root, N.seam _ _ (Finset.mem_toList.mp hi)]

lemma same (s) : (N.shelf b s).d = N.position b := by
  change b.top _ _ _ = _
  rw [Cabin.top, Cabin.rise_apply, N.star_root]
  rfl

lemma grows : Monotone (N.shelf b) := by
  intro s t h
  refine Folio.le_of_subset (by rw [N.same, N.same]) ?_
  simp only [N.cuts]
  intro j hj
  simp only [List.mem_map, Finset.mem_toList] at hj ⊢
  obtain ⟨i, hi, rfl⟩ := hj
  exact ⟨i, h hi, rfl⟩

lemma inserts : Folio.Insertions J (N.shelf b) (N.cut b) := by
  refine ⟨fun i s t e => ⟨by rw [N.same, N.same], ?_⟩⟩
  rw [N.cuts, N.cuts, show t.val = insert i s.val by ext; rw [e.mem_iff, Finset.mem_insert]]
  exact (Finset.toList_insert e.notMem).map _

def reverse : b.T :=
  N.position b - ∑ i ∈ J, (N.cut b i).1

lemma reduction : Folio.Reduction (cubeFr J) (N.shelf b) ⟨[], N.reverse b⟩ := by
  have h := (N.inserts b).reduces
  rw [Folio.lowered, N.same, N.cuts, Folio.base] at h
  simpa [reverse] using h

def Holds : Prop := ∀ s, b.Covers D (N.a s)

lemma exists_holds : ∃ b : Cabin C, N.Holds b :=
  (Filter.eventually_all.mpr (fun s => Cabin.eventually_covers D (N.valid s))).exists

abbrev slices : Subsets J ⥤ Curr C :=
  (N.grows b).functor ⋙ Folio.values (b.X M)

lemma fortune (h : N.Holds b) :
    QRel ((cubeFr J).cochain (N.slices b))
      ((cech b.I).cochain (Folio.page ⟨[], N.reverse b⟩ (b.X M))) :=
  (N.reduction b).sections (b.X M) _ (fun s => (h s).fits.regular M.obj)
    (fun s => (h s).conc M (N.high s))



abbrev occupied (_N : Needle D J M) (b : Cabin C) : Finset b.I := J.image b.axis

lemma Holds.room {N : Needle D J M} {b : Cabin C} (h : N.Holds b) : b.Room D :=
  (h full).room

variable {N b} (h : N.Holds b)
include h

lemma Holds.root : N.r ∈ b.range :=
  N.star_root full ▸ (h full).root

lemma Holds.rows : ↑J ⊆ b.range := by
  intro i hi
  refine (h full).face (Finset.mem_of_mem_erase (a := (N.a full).root) ?_)
  rw [N.leaves]
  exact hi

namespace Holds

lemma out : b.axis N.r ∉ N.occupied b := by
  intro m
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp m
  have : i = N.r := b.axis_inj (h.rows hi) h.root e
  exact N.fresh (this ▸ hi)

lemma card : (N.occupied b).card = J.card :=
  Finset.card_image_of_injOn (b.axis_inj.mono h.rows)

lemma width {i} (m : i ∈ N.occupied b) : D.width (b.k i) = N.u := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
  rw [b.k_axis (h.rows hi), N.width _ hi]

lemma formula :
    N.reverse b =
      N.position b - ∑ i ∈ N.occupied b, Twist.pair i (b.axis N.r) N.w.seam := by
  rw [occupied, Finset.sum_image (b.axis_inj.mono h.rows)]
  rfl

lemma wide (j) : (N.reverse b).width j =
    D.width (b.k j) + (if j = b.axis N.r then Wide.deg N.o else 0)
      - ∑ i ∈ N.occupied b, if j = i then N.w.mass else if j = b.axis N.r then N.w.nu else 0 := by
  rw [h.formula,Twist.width_sub,Twist.width_sum,Pi.sub_apply,Finset.sum_apply]
  congr 1
  · simp [position, Cabin.rect, Twist.width_unary]
    rfl
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Twist.width_pair (ne_of_mem_of_not_mem hi h.out), N.w.seam.mass_rev]
    rfl

lemma wide_root : (N.reverse b).width (b.axis N.r) =
    D.width N.r + Wide.deg N.o - J.card * N.w.nu := by
  rw [h.wide, ite_eq_left rfl, b.k_axis h.root, Finset.sum_congr rfl (g := fun _ => N.w.nu) ?_,
    Finset.sum_const, h.card, nsmul_eq_mul]
  intro i hi
  rw [ite_eq_right (ne_of_mem_of_not_mem hi h.out).symm, ite_eq_left rfl]

lemma wide_leaf {i} (m : i ∈ N.occupied b) :
    (N.reverse b).width i = N.u - N.w.mass := by
  simp [h.wide, h.width m, ne_of_mem_of_not_mem m h.out, m]

lemma wide_extra {i} (m : i ∉ N.occupied b) (ne : i ≠ b.axis N.r) :
    (N.reverse b).width i = D.width (b.k i) := by
  simp [h.wide, ne, m]

lemma seam (i j) :
    (N.reverse b).seam i j =
      -∑ k ∈ N.occupied b, (SeamTuple.pair k (b.axis N.r) N.w.seam) i j := by
  rw [h.formula]
  simp [position, Cabin.rect, SeamTuple.sum_apply]

lemma seam_root {i} (ne : i ≠ b.axis N.r) :
    (N.reverse b).seam i (b.axis N.r) =
      if i ∈ N.occupied b then - N.w.seam else 0 := by
  simp [h.seam, SeamTuple.pair_apply, ne]
  split <;> simp

lemma star : (N.reverse b).seam.StarOn (Finset.univ : Finset b.I) (b.axis N.r) := by
  intro i hi j hj
  simp [h.seam,SeamTuple.pair_apply,show i ≠ b.axis N.r from hi.2,show j ≠ b.axis N.r from hj.2]

lemma left : (-N.reverse b).BigOn (N.occupied b) 0 := by
  apply Twist.BigOn.of_null
  · intro i hi j hj
    simp [h.seam, SeamTuple.pair_apply,
      ne_of_mem_of_not_mem (show i ∈ N.occupied b from hi) h.out,
      ne_of_mem_of_not_mem (show j ∈ N.occupied b from hj) h.out]
  · intro i hi
    simp [h.wide_leaf hi, N.thin]

lemma right : (N.reverse b).BigOn ((N.occupied b)ᶜ : Finset b.I) 0 := by
  apply Twist.BigOn.of_null
  · intro i hi j hj
    rw [h.seam, Finset.sum_eq_zero]
    · simp
    · intro k hk
      simp [SeamTuple.pair_apply,
        (ne_of_mem_of_not_mem hk (Finset.mem_compl.mp hi)).symm,
        (ne_of_mem_of_not_mem hk (Finset.mem_compl.mp hj)).symm]
  · intro i hi
    rcases eq_or_ne i (b.axis N.r) with rfl | ne
    · simpa [h.wide_root] using N.solvent
    · rw [h.wide_extra (Finset.mem_compl.mp hi) ne]
      exact (D.width_pos _).le

open Twig

lemma sub : N.occupied b ⊆ Finset.univ.erase (b.axis N.r) :=
  fun _ m => Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem m h.out, Finset.mem_univ _⟩

abbrev extras (N : Needle D J M) (b : Cabin C) :=
  Finset.univ.erase (b.axis N.r) \ N.occupied b

def passive (N : Needle D J M) (b : Cabin C) := ∏ i ∈ extras N b, D.width (b.k i)

lemma charge :
    D.charge M.obj = b.rate M * passive N b * (D.width N.r * N.u^J.card) := by
  rw [h.room.charge, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (b.axis N.r)),
    b.k_axis h.root, ← Finset.prod_sdiff h.sub]
  have x : ∏ i ∈ N.occupied b, D.width (b.k i) = N.u^J.card :=
    (Finset.prod_congr rfl (fun i hi => h.width hi)).trans (by rw [Finset.prod_const, h.card])
  rw [x]
  change _ * (_ * (passive N b * _)) = _
  ring

lemma leaf_prod :
    ∏ i ∈ extras N b, leaf (N.reverse b) (b.axis N.r) i =
      pack (passive N b) 0 := by
  change _ = TrivSqZeroExt.inlHom ℝ ℝ (passive N b)
  rw [passive, map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨m, no⟩ := Finset.mem_sdiff.mp hi
  have ne := (Finset.mem_erase.mp m).1
  rw [leaf,h.wide_extra no ne,h.seam_root ne,ite_eq_right no]
  simp
  rfl

lemma leaf_neg {i} (m : i ∈ N.occupied b) :
    -1 * leaf (N.reverse b) (b.axis N.r) i =
      pack (N.w.mass - N.u) N.w.profile.energy := by
  rw [leaf,h.seam_root (ne_of_mem_of_not_mem m h.out), ite_eq_left m, h.wide_leaf m,
    show rrEnergy (-N.w.seam) = _ from Profile.energy_neg _]
  ext <;> simp

omit h in
private lemma sign (S : Finset b.I) (f : b.I → Coin) (r : Coin) :
    (-1 : ℝ)^S.card * (r * ∏ i ∈ S, f i).snd = (r * ∏ i ∈ S, (-1 * f i)).snd := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm]
  have : (-1 : Coin)^S.card = pack ((-1 : ℝ)^S.card) 0 :=
    (show _ = TrivSqZeroExt.inlHom ℝ ℝ ((-1 : ℝ)^S.card) by rw [map_pow,map_neg,map_one])
  rw [this, split (pack _ _), pack_fst, pack_snd, zero_mul, add_zero]

lemma bill :
    (-1 : ℝ)^J.card *
      (Twig.root ((N.reverse b).width (b.axis N.r)) *
        ∏ i ∈ N.occupied b, leaf (N.reverse b) (b.axis N.r) i).snd = N.bill := by
  calc
    _ = (Twig.root ((N.reverse b).width (b.axis N.r)) *
        ∏ _ ∈ N.occupied b, pack (N.w.mass - N.u) N.w.profile.energy).snd := by
      rw [← (Finset.prod_congr rfl (fun i hi => h.leaf_neg hi)), ← sign, h.card]
    _ = _ := by
      rw [Twig.weighted, h.wide_root]
      simp only [pack_fst,pack_snd,Finset.prod_const,h.card,Needle.bill]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => N.w.profile.energy *
        (N.w.mass - N.u) ^ (J.card-1)) ?_, Finset.sum_const, h.card, nsmul_eq_mul, mul_assoc]
      intro i hi
      rw [Finset.card_erase_of_mem hi,h.card]

lemma rr :
    (-1 : ℝ)^J.card * (N.reverse b).rrStar Finset.univ (b.axis N.r)
      = passive N b * N.bill := by
  rw [Twig.rrStar _ _ _ (Finset.mem_univ _), ← Finset.prod_sdiff h.sub,
    h.leaf_prod, mul_left_comm (Twig.root _), Twig.split (pack _ _), pack_fst, pack_snd,
    zero_mul,add_zero,mul_left_comm,h.bill]

open scoped ENNReal

theorem price :
    let H := ((cubeFr J).cochain (N.slices b)).homology J.card
    elen H ≠ ∞ ∧
      (elen H).toReal = D.charge M.obj * (N.bill / (D.width N.r * N.u^J.card)) := by
  let p := b.priced M
  have x := (p.agrees.at_euler (Finset.subset_univ _) (Finset.subset_univ _)
    h.left h.right (Finset.card_add_card_compl _).symm).betti
  rw [p.agrees.rr_star (Finset.mem_univ _) h.star,h.card,mul_left_comm,h.rr] at x
  have reg : QSlot.Regular (b.X M) [] := QSlot.regular_nil _
  dsimp only
  rw [elen_iso ((N.fortune b h).homologyIso _)]
  refine ⟨p.ok_cohom_slot reg (N.reverse b) _, ((p.len_cohom_slot reg _ _).trans x).trans ?_⟩
  rw [h.charge, ← mul_assoc, mul_assoc (b.rate M * _),
    mul_div_cancel₀ _ (mul_pos (D.width_pos _) (pow_pos N.pos J.card)).ne']

def send (s) : (N.slices b).obj s ⟶ (D.wide (N.a s) M).total :=
  (h s).send M N.o

lemma send_mono (s) : Mono (h.send s) :=
  (h s).mono_send _ _

open CategoryTheory.Limits in
lemma send_image (s) : imageSubobject (h.send s) = (D.wide (N.a s) M).cap N.o :=
  (h s).send_image _ _

@[reassoc] lemma sends {s t} (f : s ⟶ t) :
    h.send s ≫ Wide.Hom.mapTotal (D.shift D (N.a s) (N.a t) M) =
      (N.slices b).map f ≫ h.send t :=
  (h s).send_shift (h t) M le_rfl (N.mono f.le) (N.grows b f.le).1

end Holds

end Needle

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
