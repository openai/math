module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FoundryStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Clean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Ice


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry
open P2 Log BSD.Bound Short _root_.CategoryTheory CategoryTheory
open scoped Kronecker

variable {R : Realization} [R.World] {α I : Type}
    {b : Budget α} {B : α → AxBlock ℝ I}

section
variable {x y z : Wrd I} {f : Brush ∅ x x} {g : Brush ∅ y y} {e : WW.Weave x y}

/-- Permuting coordinates by a weave identifies endo matrices. -/
@[expose]
def Tracks (e : WW.Weave x y) (f : Brush ∅ x x) (g : Brush ∅ y y) : Prop :=
  ∀ p h i j, g.op.mat p h (e.e i) (e.e j) = f.op.mat p h i j

lemma Tracks.refl : Tracks (.refl _) f f := fun _ _ _ _ => rfl

lemma Tracks.symm (h : Tracks e f g) :
    Tracks e.symm g f :=
  fun p a i j => by simpa using (h p a (e.e.symm i) (e.e.symm j)).symm

lemma Tracks.square (h : Tracks e f g) (p a) :
    (Wash.weave ∅ e).hom.op.mat p a * f.op.mat p a =
      g.op.mat p a * (Wash.weave ∅ e).hom.op.mat p a := by
  change e.mat.map (Int.castRingHom _) * _ = _ * e.mat.map (Int.castRingHom _)
  rw [e.map_mat,MIso.val_perm_mul,← MIso.symm_perm,MIso.val_symm,MIso.mul_inv_perm]
  exact Matrix.ext fun i j => by simpa using (h p a (e.e.symm i) j).symm

lemma tracks_back (f : Brush ∅ x x) (w : WW.Weave y z) :
    Tracks ((WW.Weave.refl _).prod w) (f.right y) (f.right z) := by
  rintro p a ⟨i,j⟩ ⟨k,l⟩
  simp only [Brush.right_op,WOp.mat_right]
  change f.op.mat p a i k * (1 : Matrix z.ι z.ι _) (w.e j) (w.e l) =
    f.op.mat p a i k * (1 : Matrix y.ι y.ι _) j l
  simp [Matrix.one_apply]

lemma tracks_swap (f : Brush ∅ x x) (y z : Wrd I) :
    Tracks (.leftSwap ..) (f.right (y*z)) ((f.right z).left y) := by
  rintro p a ⟨i,j,k⟩ ⟨l,m,n⟩
  simp only [Brush.right_op,WOp.mat_right,Brush.left_op,WOp.mat_left]
  change (1 : Matrix y.ι y.ι _) j m * (f.op.mat p a i l * (1 : Matrix z.ι z.ι _) k n) =
    f.op.mat p a i l * (1 : Matrix (y.ι × z.ι) (y.ι × z.ι) _) (j,k) (m,n)
  by_cases h : j=m <;> simp [Matrix.one_apply,h]

end

variable [Finite I] [LinearOrder I] {w v : α → Wrd I}

/-- Cleanness for every pure urn. -/
@[expose]
def Clear (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I)
    (k : Letter → ℝ) (f : BrushAll ∅ w w) : Prop :=
  ∀ ⦃u : Urn R b B w⦄ (x : u.Pure k), u.Clean (x.ctrl.tab k) f

namespace Clear
variable {k : Letter → ℝ} {f : BrushAll ∅ w w} {g : BrushAll ∅ v v}

lemma of_clean {u : Urn R b B w} (x : u.Pure k) (h : u.Clean (x.ctrl.tab k) f) :
    Clear R b B k f :=
  fun _ y => h.of_tints (y.weave x (fun _ => .refl _))
    (fun _ => Tracks.refl.square)

lemma of_tracks (h : Clear R b B k g) (c : WrdCtrl b.u v)
    (e : ∀ i, WW.Weave (w i) (v i)) (t : ∀ i, Tracks (e i) (f i) (g i)) :
    Clear R b B k f := by
  intro _ x
  obtain ⟨_,y⟩ := x.exists_weave c e
  rw [x.ctrl.tab_perm k c (fun i => (e i).perm)]
  exact (h y).of_tints (x.weave y e) (fun i => (t i).square)

lemma patch {κ : Type} [Finite κ] (t : α → κ)
    (h : ∀ j, Clear R (b.comp (fiberIn t j)) (B ∘ fiberIn t j) k (fun i => f i.val)) :
    Clear R b B k f :=
  fun _ x => Urn.Clean.patch t x.frame (fun j =>
    let ⟨_,y,k⟩ := x.pull (fiberIn t j)
    ⟨_,k,h j y⟩)

end Clear

namespace Stove
open Factor

variable {P : Pantry} {N : ModelPlan} {F : Orchard P}
    {s : Actor} (h : Stove R P N) (pass : s.Pass R P N) (sp : s.Split) (x : I)
    {c : α → ℝ} {n : ℕ}

/-- Conclusion at one layer. -/
structure Cast (R : Realization) [R.World] (F : Orchard P) (N : ModelPlan) (m : ℕ∞) : Prop where
  catalog : ∃ C : Catalog R (F.layer m N) m, C.Pure
  clear ⦃s : Actor⦄ (pass : s.Pass R P N) (sp : s.Split)
    {α I : Type} [Finite I] [LinearOrder I] (x : I)
    {b : Budget α} {B : α → AxBlock ℝ I} {w c} :
    b.Light → (F.layer m N).Valid b B w → Lin b.u c →
    (∀ i, (w i).length < m) → Clear R b B N.cost (s.action x c w)

variable (ih : Cast R F N n)
include h pass sp ih

private lemma self_case (hb : b.Light) (hw : (F.layer n.succ N).OK n b B w) (hc : Lin b.u c)
    (top : ∀ i, (w i).Ceiling x (c i)) :
    Clear R b B N.cost (s.action x c w) :=
  let ⟨_,g⟩ := ih.catalog
  let ⟨_,y,p⟩ := h.insert g pass hb hw x hc top
  Clear.of_clean p (y.clean_d sp)

private lemma bg_case
    (hb : b.Light) (hw : (F.layer n.succ N).Valid b B w) (hc : Lin b.u c)
    (len : ∀ i, (w i).length < n)
    (a : Letter) (ha : a ∈ N.alphabet) {d} (hd : Lin b.u d)
    (top : ∀ i, (w i).Ceiling x (d i)) (le : ∀ i, c i ≤ d i) :
    Clear R b B N.cost (s.action x c (fun i => Wrd.ins a x (d i) * w i)) := by
  have old : (F.layer n.succ N).OK n b B (s.role x c w) :=
    ⟨s.valid (M := F.layer n.succ N) pass.mem hb hw x hc,
      fun i => by have := len i; simp [Actor.role]; omega⟩
  let j := (h a ha).job hb old x hd
  obtain ⟨C,g⟩ := ih.catalog
  obtain ⟨X,y,p⟩ := h.insert g (h a ha) hb old x hd
    (fun i => WW.ceiling_mul.mpr
      ⟨by simpa [WW.ceiling_iff] using le i, top i⟩)
  suffices q : Clear R b B N.cost (j.bgP (s.action x c w)) by
    exact q.of_tracks j.validP.ctrl (fun _ => .leftSwap ..)
      (fun i => tracks_swap (s.brush x (c i)) _ _)
  refine Clear.of_clean p (y.clean_bg ?_ ?_)
  · have shorter := (back_earlier hw).replace_block
      (fun i => (j.trio i).allowsA)
    exact ih.clear pass sp x hb shorter hc (fun i => Nat.cast_lt.mpr (len i)) (g j.okA)
  · have shorter := (ModelPlan.Valid.base b hw.allows a.ι).mul hw
    have v := s.valid (M := F.layer n.succ N) pass.mem hb shorter x hc
    have t := ih.clear pass sp x hb (back_earlier shorter) hc
      (fun i => Nat.cast_lt.mpr (by simpa using len i))
    exact t.of_tracks v.ctrl (fun _ => (WW.Weave.leftSwap ..).symm)
      (fun i => (tracks_swap (s.brush x (c i)) _ _).symm) (g j.ok₀)

private lemma pivot_case
    (hb : b.Light) (hw : (F.layer n.succ N).Valid b B w) (hc : Lin b.u c)
    (len : ∀ i, (w i).length < n.succ)
    (a : Letter) (ha : a ∈ N.alphabet) (d : α → ℝ) (hp : ∀ i, (w i).Pivot x (d i) a)
    (gt : ∀ i, c i < d i) :
    Clear R b B N.cost (s.action x c w) := by
  obtain ⟨_,hd,z,hz,top,lt,⟨e⟩⟩ := peel hw x d a hp
  have wz := (ModelPlan.Valid.ins hb hw.allows (a := a) ha (fun _ => x) hd).mul hz
  have k := bg_case h pass sp x ih hb hz hc
    (fun i => (lt i).trans_le (Nat.lt_succ_iff.mp (len i))) a ha hd top
    (fun i => (gt i).le)
  exact k.of_tracks (s.valid (M := F.layer n.succ N) pass.mem hb wz x hc).ctrl
    (fun i => (WW.Weave.refl _).prod (e i)) (fun i => tracks_back _ _)

omit pass sp

private lemma successor_cast : Cast R F N n.succ where
  catalog := let ⟨_,g⟩ := ih.catalog; h.successor g
  clear := by
    intro s pass sp α I _ _ x b B w c hb hw hc len
    obtain ⟨κ,_,t,u⟩ := color hw (fun i => (w i).Ceiling x (c i))
      (fun _ : Unit => x) (fun i _ d => c i < d)
      (fun i => ((w i).ceiling_or_pivot x (c i)).imp_right
        (fun ⟨a,d,h₁,h₂⟩ => ⟨(),d,a,h₂,h₁⟩))
    refine Clear.patch t (fun j => ?_)
    rcases u j with k|⟨_,a,d,ha,hp,gt⟩
    · exact self_case h pass sp x ih (hb.comp _) (w := w ∘ fiberIn t j)
        ⟨hw.comp _,fun i => Nat.lt_succ_iff.mp (Nat.cast_lt.mp (len i.val))⟩ (hc.comp _) k
    · exact pivot_case h pass sp x ih (hb.comp _) (hw.comp (fiberIn t j)) (hc.comp _)
        (fun i => Nat.cast_lt.mp (len i.val)) a ha d hp gt

omit ih

theorem stage (n : ℕ) : Cast R F N n := by
  induction n with
  | zero =>
    refine ⟨initial, ?_⟩
    intro _ _ _ α _ _ _ _ _ _ _ _ _ _ _ len
    exact Clear.patch (fun i => (Nat.not_lt_zero _ (Nat.cast_lt.mp (len i))).elim)
      (fun i : Empty => nomatch i)
  | succ n ih => exact successor_cast h ih

theorem cast_top : Cast R F N ⊤ where
  catalog := by
    refine Catalog.of_pure fun hw => ?_
    obtain ⟨m,b⟩ := hw.ctrl.length_le
    obtain ⟨C,g⟩ := (h.stage (F := F) m).catalog
    exact ⟨_,g ⟨back_valid le_top hw.valid,b⟩⟩
  clear := by
    intro _ pass sp _ _ _ _ x _ _ _ _ hb hw hc _
    obtain ⟨m,b⟩ := hw.ctrl.length_le
    exact (h.stage (F := F) m.succ).clear pass sp x hb (back_valid le_top hw) hc
      (fun i => Nat.cast_lt.mpr (Nat.lt_succ_iff.mpr (b i)))

end Stove
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry
