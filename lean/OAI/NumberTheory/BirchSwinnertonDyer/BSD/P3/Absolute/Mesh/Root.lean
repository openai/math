module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Diamond

/-!
# Representatives on faces with a root

For simplex calculations restricted to faces with a shared vertex,
representatives above a total threshold live on the tail with fixed
starts (in Laurent mode, moving just the root start back).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

namespace Mesh
open Shape
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable (M : Mesh I L) {q r : Shape I} {Z Z' : Zone I} {x y : I → ℝ}
variable {e f : Edge I} {i j z : I} {a b s t : ℝ}
variable {A B : Band}

variable {S T : Finset I} {P : I → Band} {w w' : I → ℝ}
open FM
variable {U V : Subobject L} {u : El L}
variable {τ : Prop}

def starts (τ : Prop) (P : I → Band) (ρ : I) (n : ℕ) (i : I) :=
  if τ ∧ i = ρ then (P i).lo - n else (P i).lo

def stepBox (τ : Prop) (P : I → Band) (ρ : I) (n : ℕ) (S : Finset I) :=
  panel P S (starts τ P ρ n)

/-- Allowable widths. -/
def Wide (P : I → Band) (w : I → ℝ) : Prop := ∀ i, (P i).width ≤ w i

variable {ρ : I} {n m : ℕ}

omit [Fintype I] in
lemma starts_le : starts τ P ρ n i ≤ (P i).lo := by
  unfold starts; split
  · exact sub_le_self _ (Nat.cast_nonneg _)
  · exact le_rfl

lemma stepBox_slot : (stepBox τ P ρ n S).zone ≤ slot τ P S := by
  intro x hx
  obtain ⟨a,b⟩ := mem_panel.mp hx
  refine mem_slot.mpr ⟨fun h i => ?_,b⟩
  by_cases hi : i ∈ S
  · simpa [starts,h] using a i hi
  · exact (b i hi).1

omit [Fintype I] in
lemma Wide.pos (k : Wide P w) (i) : 0 < w i := (P i).pos.trans_le (k i)

def bands (τ : Prop) (k : Wide P w) (ρ : I) (n : ℕ) (i : I) : Band :=
  ⟨starts τ P ρ n i,w i,k.pos i⟩

/-- Stage representatives in S are those in the slot and in this
canvas, independent of S as long as S includes the root. -/
def canvas (τ : Prop) (k : Wide P w) (ρ : I) (n : ℕ) :=
  (rays (starts τ P ρ n)).zone ⊓ tail (bands τ k ρ n) Finset.univ

lemma canvas_eq (k : Wide P w) (root : ρ ∈ S) :
    canvas τ k ρ n ⊓ slot τ P S =
      (stepBox τ P ρ n S).zone ⊓ tail (bands τ k ρ n) S := by
  ext x
  simp only [Zone.mem_inf,canvas,mem_tail,Finset.mem_univ,true_implies,mem_rays]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨mem_panel.mpr ⟨fun i _ => a i,(mem_slot.mp c).2⟩,fun i _ j _ => b i j⟩
  rintro ⟨p,d⟩
  obtain ⟨a,b⟩ := mem_panel.mp p
  refine ⟨⟨fun i => if l : i ∈ S then a i l else starts_le.trans (b i l).1,
    ?_⟩,stepBox_slot p⟩
  have ok i (h : i ∉ S) : x i ∈ bands τ k ρ n i := by
    have g := b i h
    have ne : i ≠ ρ := (ne_of_mem_of_not_mem root h).symm
    simp only [bands,Band.mem,starts,ne,and_false,_root_.ite_false]
    exact ⟨g.1,g.2.trans_le (add_le_add le_rfl (k i))⟩
  intro i j ne
  exact if l : i ∈ S then if u : j ∈ S then d i l j u ne else .inr (ok j u) else .inl (ok i l)

lemma canvas_critical (k : Wide P w) (di : i ≠ ρ) (dj : j ≠ ρ) (d : i ≠ j)
    (ci : w i = (P i).width) (cj : w j = (P j).width) :
    canvas τ k ρ n ≤ stripe P i ⊔ stripe P j := by
  refine Zone.le_def.mpr fun x h => ?_
  have t := mem_tail.mp (show x ∈ tail (bands τ k ρ n) Finset.univ from h.2)
    i (Finset.mem_univ _) j (Finset.mem_univ _) d
  simp only [Zone.mem_sup, mem_stripe]
  simpa [bands,Band.mem,starts,di,dj,ci,cj] using t

/-- Actual subobject of representatives in a fixed stage. -/
def portraits (τ : Prop) (k : Wide P w) (ρ : I) (n : ℕ) (S : Finset I) :=
  M.paint (canvas τ k ρ n ⊓ slot τ P S)

theorem stage_parts (h : M.steps.Injects) (k : Wide P w) (root : ρ ∈ S) (card : 7 ≤ Fintype.card I) :
    Parts (M.box (stepBox τ P ρ n S)) (M.portraits τ k ρ n S)
      (M.rel w S (M.box (stepBox τ P ρ n S))) := by
  rw [portraits, canvas_eq _ root]
  refine M.tail_box h card fun i hi => ?_
  simp [stepBox,hi,lo,bands]

omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma portraits_le {k : Wide P w} : M.portraits τ k ρ n S ≤ M.room τ P S :=
  M.paint_mono inf_le_right

theorem portraits_box (h : M.steps.Injects) (k : Wide P w)
    (root : ρ ∈ S) (card : 7 ≤ Fintype.card I) :
    M.box (stepBox τ P ρ n S) ≤ M.portraits τ k ρ n S ⊔ M.rel w S (M.room τ P S) :=
  (M.stage_parts h k root card).cover.trans
    (sup_le_sup le_rfl (M.rel_mono le_rfl (fun _ _ => le_rfl) (M.box_paint stepBox_slot)))

def lip (k : Wide P w) (ρ i : I) : Band :=
  ⟨(P i).lo, w i + w ρ, add_pos (k.pos _) (k.pos _)⟩

private lemma orient (k : Wide P w) (root : ρ ∈ S) (t : τ)
    (hu : u ∈ M.room τ P S) (ht : u ∈ M.highPart a)
    (ts : T ⊆ S) (d : ρ ∉ T) :
    ∃ v ∈ M.room τ P S, v ∈ M.highPart a ∧
      u - v ∈ M.rel w S (M.room τ P S) ∧
      ∀ i ∈ T, ∀ᶠ x in M.cuts.supp v, x i ∈ lip k ρ i := by
  induction T using Finset.induction with
  | empty => exact ⟨u,hu,ht,by rw [sub_self]; exact (M.rel ..).zero_mem,by simp⟩
  | @insert i T hi ih =>
    simp only [Finset.mem_insert, not_or] at d
    rw [Finset.insert_subset_iff] at ts
    obtain ⟨v,hv,vt,r,l⟩ := ih ts.2 d.2
    let e : Edge I := ⟨i,ρ,Ne.symm d.1⟩
    let A : Band := ⟨(P i).lo, thick w e, add_pos (k.pos _) (k.pos _)⟩
    let y := ap (M.W e A) v
    have hy : y ∈ M.room τ P S := M.W_room t ts.1 root hv
    refine ⟨y,hy,M.W_keeps_high vt,?_,?_⟩
    · rw [← sub_add_sub_cancel u v]
      exact (M.rel ..).add_mem r (mem_of_le (M.to_rel e ts.1 root)
        (mem_inf.mpr ⟨(M.room ..).sub_mem hv hy,M.W_diff e A v⟩))
    · rw [Finset.forall_mem_insert]
      exact ⟨M.supp_band.mpr (M.W_mem e A v),
        fun j hj => (M.W_spec ⟨ne_of_mem_of_not_mem hj hi,
          ne_of_mem_of_not_mem hj d.2⟩ v).band (l j hj)⟩

def anchor (k : Wide P w) (ρ : I) (a : ℝ) : ℕ :=
  ⌈(P ρ).lo + total (fun i => (lip k ρ i).hi) - (lip k ρ ρ).hi - a⌉₊

lemma root_span (k : Wide P w) (root : ρ ∈ S) :
    M.room τ P S ⊓ M.highPart a ≤
      M.box (stepBox τ P ρ (anchor k ρ a) S) ⊔ M.rel w S (M.room τ P S) := by
  by_cases t : τ
  swap
  · have eq : starts τ P ρ (anchor k ρ a) = (fun i => (P i).lo) := by ext; simp [starts,t]
    rw [room,slot_disc t,stepBox,eq,paint_zone,baseRay]
    exact inf_le_left.trans le_sup_left
  apply FM.le_iff.mpr
  intro u hu
  obtain ⟨ur,ut⟩ := mem_inf.mp hu
  obtain ⟨v,hv,vt,r,l⟩ :=
    M.orient k root t ur ut (Finset.erase_subset ρ S) (Finset.notMem_erase _ _)
  refine mem_sup.mpr ⟨_, ?_,_,r,add_sub_cancel ..⟩
  rw [← paint_zone]
  simp only [← Filter.eventually_all] at l
  apply M.supp.mp
  filter_upwards [M.supp.mpr hv,M.supp_high.mpr vt,l] with x hx hi xl
  have basic := (mem_slot.mp hx).2
  have ok (i) (ne : i ≠ ρ) : x i ∈ lip k ρ i := by
    by_cases m : i ∈ S
    · exact xl _ (Finset.mem_erase.mpr ⟨ne,m⟩)
    · exact ⟨(basic i m).1,(basic i m).2.trans_le (add_le_add le_rfl
        ((k i).trans (le_add_of_nonneg_right (k.pos ρ).le)))⟩
  refine mem_panel.mpr ⟨fun i _ => ?_,basic⟩
  by_cases ne : i ≠ ρ
  · exact starts_le.trans (ok i ne).1
  rw [not_ne_iff.mp ne, starts,_root_.ite_eq_left ⟨t,rfl⟩,anchor,sub_le_comm]
  refine le_trans ?_ (Nat.le_ceil _)
  linarith [total_rest (y := fun i => (lip k ρ i).hi) (fun i d => (ok i d).2.le)]

section
variable (h : M.steps.Injects) (card : 7 ≤ Fintype.card I)
include h card

variable (k : Wide P w) (root : ρ ∈ S)
include root

lemma portraits_strict :
    M.portraits τ k ρ n S ⊓ M.deep τ P w b S ≤ M.highPart b := by
  rw [portraits, canvas_eq _ root]
  refine le_trans ?_ (M.tail_box_injects h card (q := stepBox τ P ρ n S) (S := S)
    (P := bands τ k ρ n) (fun i hi => by simp [stepBox,hi,lo,bands]))
  exact inf_le_inf le_rfl (sup_le_sup M.rel_clique le_rfl)

lemma portraits_disjoint :
    Disjoint (M.portraits τ k ρ n S) (M.rel w S U) := by
  rw [portraits, canvas_eq _ root]
  refine (M.tail_box_disjoint h card ?_).mono_right M.rel_clique
  intro i hi; simp [stepBox,hi,lo,bands]

/-- All terms high enough represented on the same canvas, strictly. -/
theorem portraits_cover (l : a ≤ b) :
    M.room τ P S ⊓ M.highPart b ≤
      M.portraits τ k ρ (anchor k ρ a) S ⊓ M.highPart b ⊔
      M.rel w S (M.room τ P S) := by
  have p := M.portraits_box (τ := τ) h k root card (n := anchor k ρ a)
  have base := ((inf_le_inf le_rfl (M.highPart_anti l)).trans
    (M.root_span (τ := τ) k root)).trans (sup_le p le_sup_right)
  refine (le_inf base (inf_le_right.trans (show _ ≤ M.deep τ P w b S from le_sup_right))).trans ?_
  rw [sup_comm,sup_inf_assoc_of_le _ (show M.rel .. ≤ M.deep .. from le_sup_left),
    sup_comm]
  exact sup_le_sup (le_inf inf_le_left (M.portraits_strict h card k root)) le_rfl

/-- Window presentation by portraits. -/
theorem portraits_parts :
    Parts (M.pane τ P a b S)
      (M.paint (canvas τ k ρ (anchor k ρ a) ⊓ slab total a b ⊓ slot τ P S))
      (M.pane τ P a b S ⊓ M.deep τ P w b S) := by
  have l := M.paint_mono (show canvas τ k ρ (anchor k ρ a) ⊓ slab total a b ⊓ slot τ P S ≤
    slab total a b ⊓ slot τ P S from inf_le_inf inf_le_right le_rfl)
  refine Parts.mk' l inf_le_left ?_ ?_
  · change _ ≤ M.pane τ P a b S at l
    rw [inf_comm (M.pane ..), ← sup_inf_assoc_of_le _ l]
    refine le_inf ((le_inf M.pane_room M.pane_hi).trans
      ((M.portraits_cover h card k root le_rfl).trans
        (sup_le ?_ (le_sup_left.trans le_sup_right)))) le_rfl
    rw [portraits, highPart, ← paint_inf,M.paint_split _ (high total b)]
    refine sup_le
      ((M.paint_mono inf_le_right).trans (le_sup_right.trans le_sup_right))
      ((M.paint_mono ?_).trans le_sup_left)
    exact fun _ hy => ⟨⟨hy.1.1.1,hy.1.2,hy.2⟩,hy.1.1.2⟩
  intro U l r
  exact M.pane_disjoint (r.trans inf_le_left)
    ((le_inf (l.trans (M.paint_mono (inf_le_inf inf_le_left le_rfl)))
      (r.trans inf_le_right)).trans (M.portraits_strict h card k root))

end
lemma rays_scene (τ P S) (x : I → ℝ) :
    ∃ n, slot τ P S ⊓ (rays x).zone ≤ (scene τ P S n).zone := by
  obtain ⟨n,h⟩ := exists_nat_bound (fun i => (P i).lo - x i)
  refine ⟨n,?_⟩
  rintro y ⟨k,xy⟩
  obtain ⟨ys,p⟩ := mem_slot.mp k
  refine mem_panel.mpr ⟨fun i _ => ?_,p⟩
  by_cases t : τ
  · simpa [t] using (sub_le_comm.mp (h i)).trans (mem_rays.mp xy i)
  · simpa [t] using ys t i

lemma scene_slot :
    (scene τ P (S : Set I) n).zone ≤ slot τ P S := by
  intro x hx
  obtain ⟨l,p⟩ := mem_panel.mp hx
  refine mem_slot.mpr ⟨fun t i => ?_,p⟩
  by_cases hi : i ∈ S
  · simpa [t] using l i hi
  · exact (p i hi).1

/-- Agreement with the two-stage mesh definition. -/
theorem room_face :
    M.room τ P S = M.face τ P S := by
  unfold room face
  refine le_antisymm ?_ (iSup_le fun _ => M.box_paint scene_slot)
  refine M.paint_orthants 0 fun x _ => ?_
  obtain ⟨n,h⟩ := rays_scene τ P S x
  exact le_iSup_of_le n ((M.paint_mono h).trans M.paint_zone.le)

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
