module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Index

/-!
# Injection on tail supports

A tail allows one exceptional vertex among a set S; all others there must
be low (lie in their prescribed band). If S omits at least one vertex,
use a star to the omitted vertex and a two-interval argument to show
no element of the tail can be in the clique kernel sum. This works
also below an upper height cutoff. Uses `Steps.Injects`.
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


variable (M : Mesh I L) {q r : Shape I} {Z Z' : Zone I} {x y : I → ℝ}
variable {e f : Edge I} {i j z : I} {a b s t : ℝ}
variable {A B : Band}

variable {S T : Finset I} {P : I → Band} {w w' : I → ℝ}
open FM
variable {U V : Subobject L} {u : El L}

def edges (S : Finset I) : Finset (Edge I) := by
  letI : Fintype (Edge I) := Fintype.ofInjective (fun e => (e.i, e.j))
    (fun _ _ h => Edge.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  exact Finset.univ.filter fun e => e.i ∈ S ∧ e.j ∈ S

def thick (w : I → ℝ) (e : Edge I) := w e.i + w e.j

def widths (P : I → Band) (i) := (P i).width

def stripe (P : I → Band) (i) := (P i).cut (ax i)

def tail (P : I → Band) (S : Finset I) :=
  (edges S).inf fun e => stripe P e.i ⊔ stripe P e.j

@[simp] lemma mem_edges : e ∈ edges S ↔ e.i ∈ S ∧ e.j ∈ S := by
  unfold edges; simp

omit [Fintype I] in
@[simp] lemma mem_stripe : x ∈ stripe P i ↔ x i ∈ P i := Band.mem_cut

lemma mem_tail : x ∈ tail P S ↔
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i ∈ P i ∨ x j ∈ P j := by
  simp only [tail,Zone.mem_finset_inf,mem_edges,Zone.mem_sup,mem_stripe]
  exact ⟨fun h i hi j hj n => h ⟨i,j,n⟩ ⟨hi,hj⟩,fun h e k => h _ k.1 _ k.2 e.ne⟩

/-- Relations in a face: sum of the edge kernels there. -/
def rel (w : I → ℝ) (S : Finset I) (U : Subobject L) :=
  (edges S).sup fun e => U ⊓ M.K e (thick w e)

/-- Global clique kernel sum. -/
def clique (w : I → ℝ) (S : Finset I) :=
  (edges S).sup fun e => M.K e (thick w e)

lemma to_rel (e : Edge I) (hi : e.i ∈ S) (hj : e.j ∈ S) :
    U ⊓ M.K e (thick w e) ≤ M.rel w S U :=
  Finset.le_sup (f := fun e => U ⊓ M.K e (thick w e)) (mem_edges.mpr ⟨hi,hj⟩)

lemma to_clique (e : Edge I) (hi : e.i ∈ S) (hj : e.j ∈ S) :
    M.K e (thick w e) ≤ M.clique w S :=
  Finset.le_sup (f := fun e => M.K e (thick w e)) (mem_edges.mpr ⟨hi,hj⟩)

lemma rel_le : M.rel w S U ≤ U :=
  Finset.sup_le fun _ _ => inf_le_left

lemma rel_clique : M.rel w S U ≤ M.clique w S :=
  Finset.sup_mono_fun fun _ _ => inf_le_right

lemma rel_mono (st : S ⊆ T) (hw : ∀ i ∈ S, w' i ≤ w i) (l : U ≤ V) :
    M.rel w S U ≤ M.rel w' T V :=
  Finset.sup_le fun e he =>
    have ⟨hi,hj⟩ := mem_edges.mp he
    (inf_le_inf l (M.anti e (add_le_add (hw _ hi) (hw _ hj)))).trans
      (M.to_rel e (st hi) (st hj))

/-- star to z -/
private def spoke (z i : I) (a : ℝ) : Subobject L :=
  if h : i ≠ z then M.K ⟨i,z,h⟩ a else ⊥

private def fan (P : I → Band) (z : I) (S : Finset I) : Subobject L :=
  S.sup fun i => M.spoke z i (widths P i)

private lemma to_fan (hi : i ∈ S) (d : i ≠ z) :
    M.K ⟨i,z,d⟩ (widths P i) ≤ M.fan P z S :=
  (show M.spoke z i (widths P i) = _ from _root_.dite_eq_left d).ge.trans
    (Finset.le_sup (f := fun i => M.spoke z i (widths P i)) hi)

private lemma clique_fan (hz : z ∉ S) : M.clique (widths P) S ≤ M.fan P z S :=
  Finset.sup_le fun e he =>
    have ⟨hi,hj⟩ := mem_edges.mp he
    have di := ne_of_mem_of_not_mem hi hz
    have dj := ne_of_mem_of_not_mem hj hz
    (M.triangle e ⟨_,_,di⟩ ⟨_,_,dj⟩ rfl rfl rfl (P e.i).pos (P e.j).pos).trans
      (sup_le (M.to_fan hi di) (M.to_fan hj dj))

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma W_keeps_high : Keeps (M.W e A) (M.highPart a) :=
  fun _ h => M.supp_high.mp (M.W_total (M.supp_high.mpr h))

private lemma fan_remove (hi : i ∉ S) (hz : z ∉ S) (d : i ≠ z)
    (hu : u ∈ M.fan P z (insert i S) ⊔ M.highPart b) :
    ap (M.W ⟨i,z,d⟩ (P i)) u ∈ M.fan P z S ⊔ M.highPart b := by
  apply (M.steps.remove (e := ⟨i,z,d⟩) (I := P i) ?_).mp
  · simpa [fan,spoke,d,sup_assoc,M.steps_K,widths] using hu
  · refine Keeps.sup (Keeps.finset_sup fun j hj => ?_) M.W_keeps_high
    rw [spoke,_root_.dite_eq_left (ne_of_mem_of_not_mem hj hz)]
    exact M.W_leaf ⟨(ne_of_mem_of_not_mem hj hi).symm,d⟩ (P j).pos

private lemma fan_all (hz : z ∉ S) (hu : u ∈ M.fan P z S ⊔ M.highPart b)
    (l : ∀ i ∈ S, ∀ᶠ x in M.cuts.supp u, x i ∈ P i) : u ∈ M.highPart b := by
  induction S using Finset.induction with
  | empty => simpa [fan] using hu
  | @insert i S hi ih =>
    simp only [Finset.mem_insert,not_or] at hz
    simp only [Finset.forall_mem_insert] at l
    have h := M.fan_remove hi hz.2 (Ne.symm hz.1) hu
    rw [M.W_fixed.mpr (M.supp_band.mp l.1)] at h
    exact ih hz.2 h l.2

/-- Upper truncation. -/
def below (b : ℝ) : L ⟶ L := M.cuts.P (high total b)ᶜ

lemma below_low (b u) : ∀ᶠ x in M.cuts.supp (ap (M.below b) u), total x < b :=
  M.cuts.cut_low ..

lemma below_zero : ap (M.below b) u = 0 ↔ u ∈ M.highPart b := by
  rw [below,M.cut_zero,compl_compl]; rfl

lemma below_skip : u - ap (M.below b) u ∈ M.highPart b := by
  rw [below,M.cuts.ap_compl, sub_sub_cancel]
  exact M.cut_mem _ _

lemma below_keeps : Keeps (M.below b) (U ⊔ M.highPart b) :=
  fun u h => by
    rw [← sub_sub_cancel u (ap (M.below b) u)]
    exact (U ⊔ M.highPart b).sub_mem h (mem_of_le le_sup_right M.below_skip)

lemma bdd_below_W (h : M.cuts.Bdd u) (e A b) :
    M.cuts.Bdd (ap (M.below b) (ap (M.W e A) u)) := by
  apply Cuts.bdd_iff.mpr
  apply Tight.omitted e.j
  · obtain ⟨a,_,k⟩ := h.tight total
    exact ⟨a,b,(M.cuts.ev_cut _ (M.W_total (k.mono fun _ => And.left))).and (M.below_low ..)⟩
  intro i hi
  refine Tight.mono ?_ (M.cuts.cut_le ..)
  by_cases k : i = e.i
  · subst i
    exact Tight.band (M.supp_band.mpr (M.W_mem ..))
  · exact (M.W_spec ⟨k,hi⟩ u).tight (h.tight _)

/-- Clear out all but the i-spoke, without changing the part off i's
trimmed band. Then two-interval interpolation. -/
private lemma fan_two (h : M.steps.Injects) (d : i ≠ z) (hi : i ∉ S) (hz : z ∉ S)
    (gap : A.width + B.width < (P i).width)
    (k : M.cuts.Bdd u) (low : ∀ᶠ x in M.cuts.supp u, total x < b)
    (hu : u ∈ M.fan P z (insert i S) ⊔ M.highPart b)
    (off : ∀ᶠ x in M.cuts.supp (ap (M.cuts.P (A.cut (ax i))ᶜ) u),
      x z ∈ B ∧ ∀ j ∈ S, x j ∈ P j) :
    ap (M.cuts.P (A.cut (ax i))ᶜ) u = 0 := by
  induction S using Finset.induction generalizing u with
  | empty =>
    have v := M.fan_remove hi hz d hu
    simp only [fan,Finset.sup_empty,bot_sup_eq] at v
    have off := M.cuts.cut_iff.mp off
    have zero := h ⟨i,z,d⟩ _ _ _ gap _ _ k low
      (off.mono fun _ hx => or_iff_not_imp_left.mpr fun n =>
        (hx (fun c => n (Band.mem_cut.mp c))).1) (M.supp_high.mpr v)
    rw [zero,map_zero]
  | @insert j S hj ih =>
    simp only [Finset.mem_insert,not_or] at hi hz
    let e : Edge I := ⟨j,z,Ne.symm hz.1⟩
    let v := ap (M.below b) (ap (M.W e (P j)) u)
    let cut := M.cuts.P (A.cut (ax i))ᶜ
    have eq : ap cut v = ap cut u := by
      unfold v cut below
      have c : ap cut (ap (M.W e (P j)) u) = ap cut u := by
        have fix : ap (M.W e (P j)) (ap cut u) = ap cut u :=
          M.W_fixed.mpr (M.supp_band.mp (off.mono fun _ hx => hx.2 j (Finset.mem_insert_self ..)))
        unfold cut at *
        rw [M.cuts.ap_compl, ← (M.W_spec ⟨hi.1,d⟩ u).band_comm, ← map_sub, ← M.cuts.ap_compl,fix]
      rw [M.cuts.ap_comm,c,M.cuts.ap_compl,
        M.cuts.low_iff.mp (M.cuts.ev_cut _ low),sub_zero]
    rw [Finset.insert_comm] at hu
    rw [← eq]
    apply ih hi.2 hz.2 (M.bdd_below_W k ..) (M.below_low ..)
    · refine M.below_keeps (M.fan_remove ?_ ?_ (Ne.symm hz.1) hu)
      · exact Finset.mem_insert.not.mpr (not_or.mpr ⟨Ne.symm hi.1,hj⟩)
      · exact Finset.mem_insert.not.mpr (not_or.mpr ⟨d.symm,hz.2⟩)
    · rw [eq]
      exact off.mono fun _ hx => ⟨hx.1,fun t ht => hx.2 t (Finset.mem_insert_of_mem ht)⟩

private lemma clique_cut (hz : z ∉ S) (B : Band) :
    Keeps (M.cuts.P (B.cut (ax z))) (M.clique (widths P) S ⊔ M.highPart b) := by
  refine Keeps.sup (Keeps.finset_sup fun e he => ?_)
    (fun _ hu => M.supp_high.mp (M.cuts.ev_cut _ (M.supp_high.mpr hu)))
  obtain ⟨hi,hj⟩ := mem_edges.mp he
  let D : Band := ⟨0,thick (widths P) e,add_pos (P e.i).pos (P e.j).pos⟩
  have d : e.Away z :=
    ⟨(ne_of_mem_of_not_mem hi hz).symm,(ne_of_mem_of_not_mem hj hz).symm⟩
  intro u hu
  apply (M.W_zero (A := D)).mp
  rw [(M.W_spec d u).band_comm,M.W_zero.mpr hu,map_zero]

private lemma tail_trim (h : M.steps.Injects) (hz : z ∉ S) (hi : i ∈ S)
    (g : A.width < (P i).width)
    (k : M.cuts.Bdd u) (low : ∀ᶠ x in M.cuts.supp u, total x < b)
    (hu : u ∈ M.clique (widths P) S ⊔ M.highPart b)
    (su : ∀ᶠ x in M.cuts.supp u,
      x i ∈ A ∨ (x i ∉ P i ∧ x ∈ tail P S)) :
    u ∈ M.paint (A.cut (ax i)) := by
  obtain ⟨r,hr,w⟩ := exists_between (sub_pos.mpr g)
  let G := M.paint (A.cut (ax i))
  apply M.cuts.narrow (k.tight (ax z)) hr G.zero_mem (fun _ _ => G.add_mem)
  intro B hb
  unfold G
  rw [← compl_compl (A.cut _),← M.cut_zero]
  apply M.fan_two (P := P) (S := S.erase i) (B := B) h
    (ne_of_mem_of_not_mem hi hz) (Finset.notMem_erase _ _)
    (fun k => hz (Finset.mem_erase.mp k).2) (by rw [hb]; linarith)
    (k.cut _) (M.cuts.ev_cut _ low)
  · rw [Finset.insert_erase hi]
    exact mem_of_le (sup_le_sup (M.clique_fan hz) le_rfl) (M.clique_cut hz B hu)
  · rw [M.cuts.cut_iff,M.cuts.cut_iff]
    refine su.mono fun x hx xb xa => ⟨Band.mem_cut.mp xb, fun j hj => ?_⟩
    have k := hx.resolve_left fun x => xa (Band.mem_cut.mpr x)
    obtain ⟨d,jS⟩ := Finset.mem_erase.mp hj
    exact (mem_tail.mp k.2 i hi j jS d.symm).resolve_left k.1

private lemma tail_force (h : M.steps.Injects) (hz : z ∉ S) (hi : i ∈ S)
    (k : Z.Bdd) (t : Z ≤ tail P S) (low : Z ≤ (high total b)ᶜ) :
    (M.clique (widths P) S ⊔ M.highPart b) ⊓ M.paint Z ≤ M.paint (stripe P i) := by
  obtain ⟨d,m,r,l⟩ := exists_seq_strictMono_tendsto' (P i).pos
  let A (n : ℕ) : Band := ⟨(P i).lo,d n,(r n).1⟩
  let p n := (A n).cut (ax i) ⊔ (stripe P i)ᶜ
  have cover (x) (_ : x ∈ Z) : ∃ n, x ∈ p n := by
    by_cases hx : x ∈ stripe P i
    · have xi := Band.mem.mp (mem_stripe.mp hx)
      obtain ⟨n,hn⟩ := (l.eventually (lt_mem_nhds (sub_lt_iff_lt_add'.mpr xi.2))).exists
      exact ⟨n, Or.inl (Band.mem_cut.mpr ⟨xi.1,sub_lt_iff_lt_add'.mp hn⟩)⟩
    · exact ⟨0,Or.inr hx⟩
  have mo : Monotone p :=
    fun _ _ e => sup_le_sup (fun _ hx =>
      let k := Band.mem_cut.mp hx
      Band.mem_cut.mpr ⟨k.1,k.2.trans_le (add_le_add le_rfl (m.monotone e))⟩) le_rfl
  refine (inf_le_inf le_rfl (M.paint_cover k p cover)).trans ?_
  have mm : Monotone fun n => M.paint (Z ⊓ p n) :=
    fun _ _ e => M.paint_mono (inf_le_inf le_rfl (mo e))
  rw [Subobject.inf_iSup_of_monotone mm]
  refine iSup_le fun n => FM.le_iff.mpr ?_
  intro u hu
  obtain ⟨hu,k'⟩ := mem_inf.mp hu
  have su := M.supp.mpr k'
  have trim := M.tail_trim (A := A n) h hz hi (r n).2
    ⟨Z,k,su.mono fun _ => And.left⟩
    (su.mono fun _ hx => lt_of_not_ge (low hx.1))
    hu (su.mono fun _ hx => Or.imp Band.mem_cut.mp
      (fun g => ⟨mt mem_stripe.mpr g,t hx.1⟩) hx.2)
  apply mem_of_le _ trim
  refine M.paint_mono fun x hx => mem_stripe.mpr ?_
  have w := Band.mem_cut.mp hx
  exact ⟨w.1,w.2.trans (add_lt_add_of_le_of_lt le_rfl (r n).2)⟩

/-- Tail injects modulo the clique kernel sum, even strictly
for the height filtration. -/
theorem tail_injects (h : M.steps.Injects) (hz : z ∉ S) (P : I → Band) (b : ℝ) :
    M.paint (tail P S) ⊓ (M.clique (widths P) S ⊔ M.highPart b) ≤ M.highPart b := by
  refine M.orthants fun x => FM.le_iff.mpr ?_
  intro u hu
  rw [mem_inf,mem_inf] at hu
  obtain ⟨⟨t,q⟩,o⟩ := hu
  let v := ap (M.below b) u
  let Z := tail P S ⊓ ((rays x).zone ⊓ (high total b)ᶜ)
  have k : Z.Bdd := (bdd_below x b).mono inf_le_right
  have qv : v ∈ M.clique (widths P) S ⊔ M.highPart b := M.below_keeps q
  have zv : v ∈ M.paint Z :=
    M.supp.mp (M.cuts.cut_iff.mpr (((M.supp.mpr t).and (M.supp_box.mpr o)).mono
      fun _ h g => ⟨h.1,h.2,g⟩))
  have w : v ∈ M.highPart b :=
    M.fan_all hz (mem_of_le (sup_le_sup (M.clique_fan hz) le_rfl) qv)
      (fun _ hi => M.supp_band.mpr (mem_of_le (M.tail_force h hz hi k inf_le_left
        (inf_le_right.trans inf_le_right)) (mem_inf.mpr ⟨qv,zv⟩)))
  rw [← sub_add_cancel u v]
  exact (M.highPart b).add_mem M.below_skip w

theorem tail_disjoint (h : M.steps.Injects) (hz : z ∉ S) (P : I → Band) :
    Disjoint (M.paint (tail P S)) (M.clique (widths P) S) :=
  disjoint_iff_inf_le.mpr ((le_iInf fun _ =>
    (inf_le_inf le_rfl le_sup_left).trans (M.tail_injects h hz P _)).trans (M.high_sep 0).le)

lemma tail_pair (P : I → Band) (e : Edge I) :
    tail P {e.i,e.j} = stripe P e.i ⊔ stripe P e.j := by
  ext x
  simp [mem_tail,e.ne,e.ne.symm,or_comm]

theorem strict_pair (h : M.steps.Injects) (hz : e.Away z) {D : Band}
    (w : A.width + B.width ≤ D.width) :
    M.Strict (M.paint (A.cut (ax e.i) ⊔ B.cut (ax e.j))) (M.W e D) := by
  apply M.strict_iff.mpr
  intro u hu b
  refine ⟨?_,fun k => M.W_keeps_high k⟩
  intro high
  let S : Finset I := {e.i,e.j}
  let P (i : I) := if i = e.i then A else B
  have ne : z ∉ S := by simpa [S] using And.intro hz.1 hz.2
  apply mem_of_le (M.tail_injects h ne P b)
  apply mem_inf.mpr
  constructor
  · rw [tail_pair]
    simpa [stripe,P,e.ne.symm] using hu
  refine mem_sup.mpr ⟨_,mem_of_le ?_ (M.W_diff e D u),_,high,sub_add_cancel ..⟩
  refine (M.anti e ?_).trans (M.to_clique e (by simp [S]) (by simp [S]))
  simpa [thick,widths,P,e.ne.symm] using w

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
