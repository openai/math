module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Glass

/-!
# Gates in a model

In any exact scalar-window model, endogates of the register act by
linear automorphisms over ℚ. We construct the operator by its graph,
the diagonal transformed on one lane. We prove that controlled gates on
the register act by the corresponding lane-wise operators, and
composition of gates acts by composition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G SlotsLA

variable {F : Frame} {A B C : F} [Copies F] {W : Web F} [Lat W] [Blocks W]
  {d : Band} {I J : Slots}

lemma forall_write {ω : F.Ω} (p : F.L (F.copy I) ω → Prop) :
    (∀ x, p x) ↔ ∀ i, p (F.write I ω i) := (F.write I ω).forall_congr_right.symm

@[simp] lemma eval_rowsPerm (e : I ≃ J) (ω i a) :
    F.eval (F.rowsPerm A I J e) ω (F.pack (F.write I ω i, a)) =
      F.pack (F.write J ω (e i), a) := by simp [Frame.rowsPerm]

@[simp] lemma eval_rowsFuse (ω i j a) :
    F.eval (F.rowsFuse A I J) ω (F.pack (F.write I ω i, F.pack (F.write J ω j, a))) =
      F.pack (F.write (I.prod J) ω (i,j), a) := by simp [Frame.rowsFuse]

lemma ctrl_id (I : Slots) (A : F) : F.ctrl I (fun _ => F.id A) = F.id _ :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

lemma ctrl_seq (I : Slots) (g : I → (A ⟶ᵍ B)) (h : I → (B ⟶ᵍ C)) :
    F.ctrl I (fun i => g i ≫ᵍ h i) = F.ctrl I g ≫ᵍ F.ctrl I h :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

abbrev SlotPane (W : Web F) [Lat W] (A : F) (d : Band) (I : Slots) :=
  Pane (W (F.copy I ▣ A)) d

namespace Pane

def ord (g : A ⟶ᵍ B) : Pane (W A) d ≃o Pane (W B) d where
  toFun := act g
  invFun := act g⁻¹ᵍ
  left_inv x := Pane.ext (Web.inv_act g x.val)
  right_inv y := Pane.ext (Web.act_inv g y.val)
  map_rel_iff' {_ _} := (Web.ord (W := W) g).le_iff_le

abbrev ctrl (I : Slots) (g : I → (A ⟶ᵍ B)) :
    SlotPane W A d I ≃o SlotPane W B d I := ord (F.ctrl I g)

omit [Blocks W] in
@[simp] lemma val_ctrl (I : Slots) (g : I → (A ⟶ᵍ B)) (x : SlotPane W A d I) :
    (ctrl I g x).val = F.ctrl I g ▷ᵍ x.val := rfl

omit [Blocks W] in
lemma ctrl_id (x : SlotPane W A d I) : ctrl I (fun _ => F.id A) x = x := by
  exact Pane.ext (by simp [C02.ctrl_id])

omit [Blocks W] in
lemma ctrl_seq (g : I → (A ⟶ᵍ B)) (h : I → (B ⟶ᵍ C)) (x : SlotPane W A d I) :
    ctrl I (fun i => g i ≫ᵍ h i) x = ctrl I h (ctrl I g x) :=
  Pane.ext (by simp [C02.ctrl_seq])

lemma ctrl_perm (e : I ≃ J) (g : J → (A ⟶ᵍ B)) (x : SlotPane W A d I) :
    ctrl J g ((bandCell W A d).perm I J e x) =
      (bandCell W B d).perm I J e (ctrl I (fun i => g (e i)) x) := by
  apply Pane.ext
  simp only [val_ctrl, bandCell, val_act, ← Web.act_seq]
  congr 1
  exact F.faithful (by simp [Frame.forall_pack, forall_write])

lemma ctrl_stack (I J : Slots) (g : I.prod J → (A ⟶ᵍ B)) (x : I → SlotPane W A d J) :
    ctrl (I.prod J) g ((bandCell W A d).stack I J x) =
      (bandCell W B d).stack I J (fun i => ctrl J (fun j => g (i,j)) (x i)) := by
  apply Pane.ext
  simp only [val_ctrl, bandCell, val_act, val_stack]
  rw [← Blocks.ctrl_stack, ← Web.act_seq, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  exact fun _ _ _ _ => F.eval_ctrl ..

end Pane

namespace Glass

variable (m : Glass W A d)

lemma injective (I : Slots) : Function.Injective (m.read (I := I)) :=
  fun x y h => le_antisymm ((m.read_le x y).mp h.le) ((m.read_le y x).mp h.ge)

lemma mem_perm (I J : Slots) (e : I ≃ J) (x) (y : J → m.V) :
    y ∈ m.read ((bandCell W A d).perm I J e x) ↔ (fun i => y (e i)) ∈ m.read x := by
  rw [m.read_perm, Submodule.mem_map_equiv]
  rw [show (relabel m.V e).symm y = (fun i => y (e i)) from by
    apply (relabel m.V e).injective
    rw [LinearEquiv.apply_symm_apply]
    ext
    simp]

lemma mem_stripe (I J : Slots) (x) (y : I.prod J → m.V) :
    y ∈ m.read ((bandCell W A d).stack I J x) ↔
      ∀ i, (fun j => y (i,j)) ∈ m.read (x i) := by
  rw [m.read_stack]
  rfl

/-! ### Graphs on a doubled slot set -/

abbrev dbl (I : Slots) := Slots.two.prod I

def copyRoute (I : Slots) : Cell.Route I (dbl I) where
  toFun x i := x i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma expand_copyRoute (x : I → m.V) (i : dbl I) :
    expand m.V (copyRoute I) x i = x i.2 := by
  apply dual_ext
  intro f
  rw [eval_expand]
  rfl

def diag (I : Slots) := m.map (copyRoute I) ⊤

lemma mem_diag (x : dbl I → m.V) :
    x ∈ m.read (m.diag I) ↔ ∀ i, x (false,i) = x (true,i) := by
  rw [diag, m.read_map, m.read_top, Submodule.mem_map]
  constructor
  · rintro ⟨y, _, rfl⟩ i
    rw [m.expand_copyRoute, m.expand_copyRoute]
  · intro h
    refine ⟨fun i => x (false,i), trivial, ?_⟩
    funext ⟨b,i⟩
    rw [m.expand_copyRoute]
    cases b
    · rfl
    · exact h i

def pair (x y : SlotPane W A d I) : SlotPane W A d (dbl I) :=
  (bandCell W A d).stack .two I (fun b => cond b y x)

lemma mem_pair (x y : SlotPane W A d I) (v : dbl I → m.V) :
    v ∈ m.read (pair x y) ↔
      (fun i => v (false,i)) ∈ m.read x ∧ (fun i => v (true,i)) ∈ m.read y := by
  rw [pair, m.mem_stripe, Bool.forall_bool]
  rfl

def sndCtrl (I : Slots) (g : I → (A ⟶ᵍ A)) : dbl I → (A ⟶ᵍ A) :=
  fun i => cond i.1 (g i.2) (F.id A)

lemma ctrl_pair (g : I → (A ⟶ᵍ A)) (x y : SlotPane W A d I) :
    Pane.ctrl (dbl I) (sndCtrl I g) (pair x y) = pair x (Pane.ctrl I g y) := by
  rw [pair, Pane.ctrl_stack, pair]
  congr 1
  funext b
  cases b
  · exact Pane.ctrl_id x
  · rfl

def graph (I : Slots) (g : I → (A ⟶ᵍ A)) :=
  Pane.ctrl (dbl I) (sndCtrl I g) (m.diag I)

lemma mem_graph_maps (g : I → (A ⟶ᵍ A)) (x) (v : dbl I → m.V)
    (hv : v ∈ m.read (m.graph I g)) (hx : (fun i => v (false,i)) ∈ m.read x) :
    (fun i => v (true,i)) ∈ m.read (Pane.ctrl I g x) := by
  have h : m.diag I ⊓ pair x ⊤ ≤ pair ⊤ x := by
    rw [← m.read_le, m.read_inf]
    intro w hw
    rw [Submodule.mem_inf] at hw
    rcases hw with ⟨d, a⟩
    rw [m.mem_diag] at d
    rw [m.mem_pair, m.read_top] at a ⊢
    exact ⟨trivial, (funext d) ▸ a.1⟩
  replace h := (Pane.ctrl (dbl I) (sndCtrl I g)).monotone h
  rw [map_inf, ctrl_pair, ctrl_pair, map_top, ← m.read_le, m.read_inf] at h
  have hv' : v ∈ m.read (pair x ⊤) := by
    rw [m.mem_pair, m.read_top]
    exact ⟨hx, trivial⟩
  exact ((m.mem_pair ..).mp (h ⟨hv, hv'⟩)).2

lemma join_graph (I : Slots) (g : I → (A ⟶ᵍ A)) :
    m.read (m.graph I g) ⊔ m.read (pair ⊥ ⊤) = ⊤ := by
  have h : m.diag I ⊔ pair ⊥ ⊤ = ⊤ := by
    apply m.injective
    rw [m.read_sup, m.read_top]
    apply top_unique
    intro v _
    let w : dbl I → m.V := fun i => v (false,i.2)
    rw [Submodule.mem_sup]
    refine ⟨w, (m.mem_diag _).mpr (fun _ => rfl), v - w, ?_, add_sub_cancel ..⟩
    rw [m.mem_pair, m.read_bot, m.read_top, Submodule.mem_bot]
    exact ⟨by ext; exact sub_self _, trivial⟩
  replace h := congrArg (Pane.ctrl (dbl I) (sndCtrl I g)) h
  rw [map_sup, ctrl_pair, map_top, map_top] at h
  rw [← m.read_sup, graph, h, m.read_top]

abbrev one := Slots.of Unit

abbrev single (g : A ⟶ᵍ A) := m.read (m.graph one (fun _ => g))

def fst (g : A ⟶ᵍ A) : m.single g →ₗ[ℚ] m.V where
  toFun v := v.val (false,())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma bij_fst (g : A ⟶ᵍ A) : Function.Bijective (m.fst g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h
    change v (false,()) = 0 at h
    have hy := m.mem_graph_maps _ ⊥ v hv (by
      rw [m.read_bot, Submodule.mem_bot]
      exact funext fun _ => h)
    rw [map_bot, m.read_bot, Submodule.mem_bot] at hy
    apply Subtype.ext
    funext ⟨b,_⟩
    cases b
    · exact h
    · exact congrFun hy ()
  · intro x
    have h : (fun _ => x) ∈ m.single g ⊔ m.read (pair ⊥ ⊤) := by
      rw [single, m.join_graph]
      trivial
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp h
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [m.mem_pair, m.read_bot, Submodule.mem_bot] at hw
    exact (add_eq_left.mpr (show w (false,()) = 0 from congrFun hw.1 ())).symm.trans
      (congrFun e (false,()))

def fstEquiv (g : A ⟶ᵍ A) := LinearEquiv.ofBijective (m.fst g) (m.bij_fst g)

/-- Linear action of an endogate. -/
def operate (g : A ⟶ᵍ A) : m.V →ₗ[ℚ] m.V :=
  (LinearMap.proj (true,())).comp ((m.single g).subtype.comp (m.fstEquiv g).symm.toLinearMap)

lemma mem_single (g : A ⟶ᵍ A) (v : dbl one → m.V) :
    v ∈ m.single g ↔ m.operate g (v (false,())) = v (true,()) := by
  change _ ↔ ((m.fstEquiv g).symm (v (false,()))).val (true,()) = _
  constructor
  · intro h
    change ((m.fstEquiv g).symm (m.fstEquiv g ⟨v, h⟩)).val _ = _
    rw [LinearEquiv.symm_apply_apply]
  · intro h
    have e : ((m.fstEquiv g).symm (v (false,()))).val = v := by
      funext ⟨b,_⟩
      cases b
      · exact (m.fstEquiv g).apply_symm_apply _
      · exact h
    rw [← e]
    exact Subtype.property _

@[simp] lemma operate_id (v : m.V) : m.operate (F.id A) v = v := by
  apply (m.mem_single (F.id A) (fun _ => v)).mp
  have h : sndCtrl one (fun _ => F.id A) = fun _ => F.id A := by
    funext ⟨b,_⟩
    cases b <;> rfl
  rw [single, graph, h, Pane.ctrl_id, m.mem_diag]
  intro; rfl

/-! ### Striped graphs -/

def dblEq (I : Slots) : (I.prod (dbl one)).idx ≃ (dbl I).idx :=
  ⟨fun i => (i.2.1,i.1), fun i => (i.2,i.1,()), fun _ => rfl, fun _ => rfl⟩

lemma stripe_diag (I : Slots) :
    m.diag I = (bandCell W A d).perm (I.prod (dbl one)) (dbl I) (dblEq I)
      ((bandCell W A d).stack I (dbl one) (fun _ => m.diag one)) := by
  apply m.injective
  ext v
  rw [m.mem_diag, m.mem_perm, m.mem_stripe]
  apply forall_congr' fun i => ?_
  rw [m.mem_diag]
  exact ⟨fun h _ => h, fun h => h ()⟩

lemma stripe_graph (g : I → (A ⟶ᵍ A)) :
    m.graph I g = (bandCell W A d).perm (I.prod (dbl one)) (dbl I) (dblEq I)
      ((bandCell W A d).stack I (dbl one) (fun i => m.graph one (fun _ => g i))) := by
  rw [graph, m.stripe_diag I, Pane.ctrl_perm, Pane.ctrl_stack]
  rfl

lemma mem_graph (g : I → (A ⟶ᵍ A)) (v : dbl I → m.V) :
    v ∈ m.read (m.graph I g) ↔ ∀ i, m.operate (g i) (v (false,i)) = v (true,i) := by
  rw [m.stripe_graph g, m.mem_perm, m.mem_stripe]
  exact forall_congr' fun i => m.mem_single _ _

lemma operate_mem (g : I → (A ⟶ᵍ A)) (x : SlotPane W A d I)
    (v : I → m.V) (hv : v ∈ m.read x) :
    (fun i => m.operate (g i) (v i)) ∈ m.read (Pane.ctrl I g x) :=
  m.mem_graph_maps g x (fun i => cond i.1 (m.operate (g i.2) (v i.2)) (v i.2))
    ((m.mem_graph ..).mpr (fun _ => rfl)) hv

lemma operate_seq (g h : A ⟶ᵍ A) (x : m.V) :
    m.operate (g ≫ᵍ h) x = m.operate h (m.operate g x) := by
  let v : dbl one → m.V := fun i => cond i.1 (m.operate g x) x
  have hv := (m.mem_graph (fun _ => g) v).mpr (fun _ => rfl)
  let k (f : A ⟶ᵍ A) := sndCtrl one (fun _ => f)
  have e : Pane.ctrl (dbl one) (k h) (m.graph one (fun _ => g)) =
      m.graph one (fun _ => g ≫ᵍ h) := by
    rw [graph, ← Pane.ctrl_seq, graph,
      show (fun i => k g i ≫ᵍ k h i) = k (g ≫ᵍ h) by
        funext ⟨b,_⟩
        cases b
        · exact F.id_seq _
        · rfl]
  have hm := m.operate_mem (k h) _ v hv
  rw [e, m.mem_graph] at hm
  have hh : m.operate (g ≫ᵍ h) (m.operate (F.id A) x) = m.operate h (m.operate g x) := hm ()
  rwa [m.operate_id] at hh

def auto (g : A ⟶ᵍ A) : m.V ≃ₗ[ℚ] m.V where
  __ := m.operate g
  toFun := m.operate g
  invFun := m.operate g⁻¹ᵍ
  left_inv x := by rw [← m.operate_seq, F.seq_inv, m.operate_id]
  right_inv x := by rw [← m.operate_seq, F.inv_seq_self, m.operate_id]

def lanes {ι : Type} (g : ι → (A ⟶ᵍ A)) : (ι → m.V) ≃ₗ[ℚ] ι → m.V :=
  LinearEquiv.piCongrRight (fun i => m.auto (g i))

lemma read_ctrl (g : I → (A ⟶ᵍ A)) (x : SlotPane W A d I) :
    m.read (Pane.ctrl I g x) = (m.read x).map (m.lanes g).toLinearMap := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_map_equiv]
    have h := m.operate_mem (fun i => (g i)⁻¹ᵍ) _ v hv
    rw [← Pane.ctrl_seq, show (fun i => g i ≫ᵍ (g i)⁻¹ᵍ) = _ from
      funext fun _ => F.seq_inv _, Pane.ctrl_id] at h
    exact h
  · rintro v ⟨w, hw, rfl⟩
    exact m.operate_mem g x w hw

end Glass
end OAI.NumberTheory.BSD.RADCOM.C02
