module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Pane

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Cloth
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Function

variable {W : Coh} [W.Core] {G : QGroup} {L : Weaver W G} [L.Ready]
variable {ι J K : Type} (c : L.Cloth ι)
variable (P Q : ι → Portion) (d : ι ↪ ℝ)

def paneAt (i : ι) := L.pane (c.color i) (c.width i) (P i)
def sprout (i : ι) := L.shoot (c.color i) (c.width i) (P i)
def shift (i : ι) := L.move (c.color i) (d i) (c.width i) (P i) (Q i)

lemma shift_on (i) : c.shift P Q d i :ₒ c.paneAt P i ⟶ (c.recolor d).paneAt Q i :=
  L.move_on ..

lemma apart_pane {i j} (h : i ≠ j) : (c.paneAt P i).Apart (c.paneAt P j) :=
  (L.pane_colors ..).apart (L.pane_colors ..) (by simpa using h)

lemma commute_pane : Pairwise (Commute on c.paneAt P) :=
  fun _ _ h => (c.apart_pane P h).commute

lemma commute_shift : Pairwise (Commute on c.shift P Q d) := by
  intro i j h
  apply Arr.commute_of_apart
  · rw [(c.shift_on ..).src, (c.shift_on ..).src]
    exact c.apart_pane _ h
  · rw [(c.shift_on ..).tgt, (c.shift_on ..).tgt]
    exact (c.recolor d).apart_pane _ h

lemma commute_sprout : Pairwise (Commute on c.sprout P) := by
  intro i j h
  unfold sprout
  apply Arr.commute_of_apart
  · rw [(L.shoot_on ..).src, (L.shoot_on ..).src]
    exact (L.port_colors ..).apart (L.port_colors ..) (by simpa using h)
  · exact c.apart_pane _ h

lemma germ_on (i) : W.νη.arr (c.sprout P i) :ₒ c.fiber i ⟶ W.νη.ob (c.paneAt P i) :=
  W.νη.arr_on (L.shoot_on ..)

lemma germ_ker [L.Masked] (i) :
    (W.νη.arr (c.sprout P i)).ker = c.mask i (P i).l (P i).r := by
  rw [← W.νη.cut_kerT]
  exact L.shoot_ker ..

variable [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι}

def canopy := batch (c.paneAt P)
def out := W.νη.arr (batch (c.sprout P))
def transfer := batch (c.shift P Q d)

lemma transfer_on : c.transfer P Q d :ₒ c.canopy P ⟶ (c.recolor d).canopy Q :=
  Arr.ten_on fun _ _ => c.shift_on ..

lemma out_epi : (c.out P).Epi := W.νη.epi_arrT (Arr.epi_ten fun _ _ => L.shoot_epi ..)

lemma out_integral : W.Integral c.obj (c.canopy P).widen (c.out P) := by
  let x (i) := L.port (c.color i) (c.width i)
  have e : (batch x).widen = c.obj := Finset.map_ten' _ Ob.widen_one Ob.widen_mul _ _
  rw [← e]
  have t : batch (c.sprout P) :ₒ batch x ⟶ c.canopy P := Arr.ten_on fun _ _ => L.shoot_on ..
  exact ⟨W.bundle_widen _, W.bundle_widen _, W.νη.arr_on t,
    _, W.NIncl.arr_on t, rfl⟩

lemma out_on : c.out P :ₒ c.baseOb ⟶ W.νη.ob (c.canopy P) := (c.out_integral P).on

lemma canopy_split (h : Divides f g) :
    c.canopy P = (c.pull f).canopy (P ∘ f) * (c.pull g).canopy (P ∘ g) :=
  batch_split (c.commute_pane P) h

lemma canopy_peel {i} (h : Removes i f) :
    c.canopy P = c.paneAt P i * (c.pull f).canopy (P ∘ f) :=
  batch_peel (c.commute_pane P) h

lemma canopy_pair {i j} (h : i ≠ j) :
    c.canopy P = c.paneAt P i * c.paneAt P j * (c.erase₂ i j).canopy (P ∘ Subtype.val) :=
  batch_peel_pair (c.commute_pane P) h

lemma out_split (h : Divides f g) :
    c.out P = (c.pull f).out (P ∘ f) * (c.pull g).out (P ∘ g) := by
  rw [out, batch_split (c.commute_sprout P) h, W.νη.arr_mulT]
  rfl

lemma out_peel {i} (h : Removes i f) :
    c.out P = W.νη.arr (c.sprout P i) * (c.pull f).out (P ∘ f) := by
  rw [out, batch_peel (c.commute_sprout P) h, W.νη.arr_mulT]
  rfl

lemma out_pair {i j} (h : i ≠ j) :
    c.out P = W.νη.arr (c.sprout P i) * W.νη.arr (c.sprout P j) *
      (c.erase₂ i j).out (P ∘ Subtype.val) := by
  rw [out, batch_peel_pair (c.commute_sprout P) h, W.νη.arr_mulT, W.νη.arr_mulT]
  rfl

lemma out_batch :
    c.out P = batch (fun i => W.νη.arr (c.sprout P i)) :=
  Finset.map_ten' _ W.νη.arr_one W.νη.arr_mulT _ _

lemma transfer_out [L.Masked] (h : ∀ i, (Q i).seg ⊆ (P i).seg) :
    W.νη.arr (c.transfer P Q d) ⊚ c.out P =
      (c.recolor d).out Q ⊚ c.paintG d := by
  rw [transfer, batch, Finset.map_ten' _ W.νη.arr_one W.νη.arr_mulT, c.out_batch,
    (c.recolor d).out_batch, c.paintG_batch]
  unfold batch
  rw [Arr.ten_comp_ten, Arr.ten_comp_ten]
  · apply Finset.ten_congr rfl
    intro i _
    change W.νη.arr (L.move ..) ⊚ W.νη.arr (L.shoot ..) =
      W.νη.arr (L.shoot (d i) (c.width i) (Q i)) ⊚ W.νη.arr (L.tint _ _ _)
    rw [← W.νη.arr_compT (L.move_on ..).src.symm, L.move_shoot _ _ _ (h i)]
    exact W.νη.arr_compT ((L.tint_on ..).tgt.trans (L.shoot_on ..).src.symm)
  · exact fun i _ => (c.dyeG_on d i).tgt.trans ((c.recolor d).germ_on ..).src.symm
  · exact fun _ _ => (c.germ_on ..).tgt.trans (W.νη.arr_on (c.shift_on ..)).src.symm

lemma transfer_out_same [L.Masked] (h : ∀ i, (Q i).seg ⊆ (P i).seg) :
    W.νη.arr (c.transfer P Q c.color) ⊚ c.out P = c.out Q := by
  rw [c.transfer_out _ _ _ h, paintG, c.paint_self, W.η.arr_idT]
  exact Arr.comp_id (c.out_on Q).src

lemma out_wide (h : ∀ i, c.width i ≤ (P i).size) :
    c.out P = c.baseOb.id := by
  rw [c.out_batch, c.base_batch, batch, batch, Ob.id_ten]
  refine Finset.ten_congr rfl fun i _ => ?_
  rw [sprout, L.shoot_full _ _ _ (h i)]
  exact W.νη.arr_idT _

variable (E : Edges ι (Profile G)) (F : ι → Profile G)

/-- Queried section after exits. -/
def qsec := (c.out P).map (c.sec E ⊓ c.kernels F)

lemma qsec_zero : c.qsec P E 0 = (c.out P).map (c.sec E) := by
  rw [qsec, c.kernels_zero, inf_eq_left.mpr (c.sec_le E)]

lemma qsec_le_zero : c.qsec P E F ≤ c.qsec P E 0 := by
  rw [c.qsec_zero]
  exact (c.out P).map_mono inf_le_left

lemma qsec_clear : W.Clear (c.canopy P).widen (c.qsec P E 0) := by
  rw [c.qsec_zero]
  exact (c.clear_sec E).map (c.out_integral P) (W.neutral_widen _)

lemma qsec_le : c.qsec P E F ≤ (W.νη.ob (c.canopy P)).full :=
  (c.qsec_le_zero ..).trans (c.qsec_clear ..).le

lemma qsec_free : c.qsec P 0 0 = (W.νη.ob (c.canopy P)).full := by
  rw [c.qsec_zero, c.sec_zero, full, ← (c.out_integral P).on.src,
    Arr.map_full rfl, (c.out_epi P).im, (c.out_on P).tgt]

lemma qsec_reindex (h : Function.Surjective f) :
    c.qsec P E F = (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) := by
  rw [qsec, out, batch_reindex (c.commute_sprout P) h, c.sec_reindex h, c.kernels_reindex h]
  rfl

lemma transfer_qsec [L.Masked] (h : ∀ i, (Q i).seg ⊆ (P i).seg) :
    (W.νη.arr (c.transfer P Q d)).map (c.qsec P E F) = (c.recolor d).qsec Q E F := by
  rw [qsec, ← Arr.map_comp, c.transfer_out _ _ _ h, Arr.map_comp,
    (c.iso_paintG d).mono.map_inf, c.paintG_sec, c.paintG_kernels]
  rfl

lemma prod_qsec (h : Divides f g) :
    (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) *
      (c.pull g).qsec (P ∘ g) (E.submatrix g) (F ∘ g) =
    (c.out P).map (((c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g)) ⊓
      c.kernels F) := by
  rw [c.out_split _ h, c.kernels_split h]
  rw [Cut.mul_inf_mul_cut ((c.pull f).sec_le _) ((c.pull f).kernels_le _)
    ((c.pull g).sec_le _) ((c.pull g).kernels_le _)]
  symm
  apply Arr.map_mul_cut
  · rw [((c.pull f).out_on _).src]
    exact inf_le_left.trans ((c.pull f).sec_le _)
  · rw [((c.pull g).out_on _).src]
    exact inf_le_left.trans ((c.pull g).sec_le _)

lemma qsec_split (h : Divides f g) (e : ∀ i j, E (f i) (g j) = 0) :
    c.qsec P E F = (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) *
      (c.pull g).qsec (P ∘ g) (E.submatrix g) (F ∘ g) := by
  rw [c.prod_qsec _ _ _ h, ← c.sec_split h e]
  rfl

lemma qsec_le_split (h : Divides f g) :
    c.qsec P E F ≤ (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) *
      (W.νη.ob ((c.pull g).canopy (P ∘ g))).full := by
  refine le_trans ?_ (mul_le_mul' le_rfl ((c.pull g).qsec_le _ (E.submatrix g) (F ∘ g)))
  rw [c.prod_qsec _ _ _ h]
  exact (c.out P).map_mono (inf_le_inf (c.sec_le_split h E) le_rfl)

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Cloth
