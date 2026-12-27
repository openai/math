module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Lantern

/-!
# Linear ballot lifting for urns

At urns and a panel, `Shade` means liftability with evidence
at given matrices (not necessarily single operators).
This is closed under composition and ℤ-linear operations, and on
brush matrices (given openness) is equivalent to the single-operator lifting condition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short BSD.Bound

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
  {b : Budget α} {B : α → AxBlock ℝ I}
  {w v : α → Wrd I}
  {k l : Letter → ℝ}
  {u : Urn R b B w} {t : Urn R b B v}

namespace Urn

variable {P : Panel b I} {hp : P.Safe}

/-- Evidence liftable, with arch keys as the panel permits. -/
def Shade (u : Urn R b B w) (t : Urn R b B v) (hp : P.Safe)
    (M : Ballot w v) : Prop :=
  ∀ x, ∃ (V : Set I) (_ : OpenOn R B P V), ∃ f,
    Evidence (ArchKeys V) f M ∧ (u.rig hp x).Lift (t.rig hp x) f

namespace Shade
variable {M N : Ballot w v}

lemma zero : u.Shade t hp 0 :=
  fun _ => ⟨_, openOn_empty _ _ _, _, .zero, Rig.lift_zero _ _⟩

lemma one : u.Shade u hp 1 :=
  fun _ => ⟨_, openOn_empty _ _ _, _, .id, Rig.lift_id _⟩

lemma sub (h : u.Shade t hp M) (k : u.Shade t hp N) : u.Shade t hp (M - N) := by
  intro x
  obtain ⟨_,a,_,e,h⟩ := h x
  obtain ⟨_,a',_,e',k⟩ := k x
  exact ⟨_, a.union a', _,
    (e.arch_mono Set.subset_union_left).sub (e'.arch_mono Set.subset_union_right), h.sub k⟩

def group (u : Urn R b B w) (t : Urn R b B v) (hp : P.Safe) :
    AddSubgroup (Ballot w v) where
  carrier := {M | u.Shade t hp M}
  zero_mem' := zero
  neg_mem' h := by simpa using zero.sub h
  add_mem' h k := by simpa using sub h (zero.sub k)

lemma zsmul (h : u.Shade t hp M) (z : ℤ) : u.Shade t hp (z • M) :=
  (group u t hp).zsmul_mem h z

lemma sum {ι : Type*} [Fintype ι] {X : ι → Ballot w v} (h : ∀ i, u.Shade t hp (X i)) :
    u.Shade t hp (∑ i, X i) :=
  (group u t hp).sum_mem (fun i _ => h i)

lemma mul {z : α → Wrd I} {s : Urn R b B z} {J : Ballot v z}
    (g : t.Shade s hp J) (h : u.Shade t hp M) :
    u.Shade s hp (fun i p f => J i p f * M i p f) := by
  intro x
  obtain ⟨_,a,_,e,h⟩ := h x
  obtain ⟨_,a',_,e',g⟩ := g x
  exact ⟨_, a.union a', _,
    (e.arch_mono Set.subset_union_left).comp (e'.arch_mono Set.subset_union_right), h.comp g⟩

lemma lift (h : u.Shade t hp M) {V : Set I} (a : OpenOn R B P V)
    {x} {f} (e : Evidence (ArchKeys V) f M) :
    (u.rig hp x).Lift (t.rig hp x) f :=
  let ⟨_,o,_,d,h⟩ := h x
  h.congr ((d.arch_mono Set.subset_union_left).arch_eq (e.arch_mono Set.subset_union_right)
    (o.union a) fun _ _ _ => rfl)

lemma congr (h : u.Shade t hp M) {N : Ballot w v}
    (eq : ∀ i p g, M i p g = N i p g) : u.Shade t hp N :=
  (funext fun i => funext fun p => funext (eq i p)) ▸ h

end Shade

lemma Paints.shade {V : Set I} {f : BrushAll V w v} (h : u.Paints t hp f) :
    u.Shade t hp (fun i => (f i).op.mat) :=
  fun x => ⟨_, h.active, _, h.active.evidence f x, h.run x⟩

lemma Paints.of_shade {V : Set I} {f : BrushAll V w v} (a : OpenOn R B P V)
    (h : u.Shade t hp (fun i => (f i).op.mat)) :
    u.Paints t hp f :=
  ⟨a, fun x => h.lift a (a.evidence f x)⟩

abbrev Board (w v : α → Wrd I) := ∀ i, Matrix (v i).ι (w i).ι ℤ

omit [Finite I] [LinearOrder I] in
def coats (w v : α → Wrd I) : Board w v →+ Ballot w v where
  toFun F i _ _ := (F i).castInt _
  map_zero' := funext fun _ => funext fun _ => funext fun _ => Matrix.castInt_zero _
  map_add' _ _ := funext fun _ => funext fun _ => funext fun _ => Matrix.castInt_add _ _ _

abbrev Slip (u : Urn R b B w) (t : Urn R b B v) (hp : P.Safe) (F : Board w v) :=
  u.Shade t hp (coats _ _ F)

variable {F : Board w v}

lemma Slip.one : u.Slip u hp 1 :=
  Shade.one.congr (fun _ _ _ => (Matrix.castInt_one _).symm)

lemma Slip.mul {z} {s : Urn R b B z} {G : Board v z}
    (g : t.Slip s hp G) (f : u.Slip t hp F) :
    u.Slip s hp (fun i => G i * F i) :=
  (Shade.mul g f).congr (fun _ _ _ => (Matrix.castInt_mul _ _ _).symm)

lemma Slip.sum {ι : Type*} [Fintype ι] {X : ι → Board w v} (h : ∀ i, u.Slip t hp (X i)) :
    u.Slip t hp (∑ i, X i) := by rw [Slip, map_sum]; exact Shade.sum h

lemma Slip.zsmul (f : u.Slip t hp F) (z : ℤ) : u.Slip t hp (z • F) := by
  rw [Slip, map_zsmul]
  exact Shade.zsmul f z

lemma Slip.paints (f : u.Slip t hp F) (hu : ∀ i, WW.Uniform (w i) (v i) (F i)) :
    u.Paints t hp (fun i => Brush.uniform ∅ _ (hu i)) :=
  Paints.of_shade (openOn_empty _ _ _) f

lemma Uniform.slip (h : u.Uniform t) (hp : P.Safe)
    (hu : ∀ i, WW.Uniform (w i) (v i) (F i)) (hb : BoxMat F) : u.Slip t hp F :=
  ((h _ hu hb).on hp).shade

variable {w' v' : α → Wrd I} {u' : Urn R b B w'} {t' : Urn R b B v'}
  {V W : Set I} {e : WashAll V w w'} {d : WashAll W v v'}
  {M : Ballot w v} {N : Ballot w' v'}

/-- Cancel a pair of tintings. -/
lemma Shade.of_tints (a : u.Tints u' hp e) (b : t.Tints t' hp d)
    (h : u'.Shade t' hp N)
    (sq : ∀ i p g, N i p g * (e i).hom.op.mat p g =
      (d i).hom.op.mat p g * M i p g) :
    u.Shade t hp M :=
  (b.inv.shade.mul (h.mul a.hom.shade)).congr (fun i p g => by
    rw [sq, ← Matrix.mul_assoc, (d i).hom_inv, Matrix.one_mul])

lemma Tints.of_tints {V₀ V₁ : Set I}
    {r : WashAll V₀ w v} {s : WashAll V₁ w' v'}
    (a : u.Tints u' hp e) (b : t.Tints t' hp d)
    (o : OpenOn R B P V₀)
    (h : u'.Tints t' hp s)
    (sq : ∀ i p g, (s i).hom.op.mat p g * (e i).hom.op.mat p g =
      (d i).hom.op.mat p g * (r i).hom.op.mat p g) :
    u.Tints t hp r := by
  refine Tints.of_both (Paints.of_shade o (Shade.of_tints a b h.hom.shade sq))
    (Paints.of_shade o (Shade.of_tints b a h.inv.shade ?_))
  intro i p g
  calc
    _ = (s i).inv.op.mat p g * (((d i).hom.op.mat p g * (r i).hom.op.mat p g) *
        (r i).inv.op.mat p g) := by rw [Matrix.mul_assoc, (r i).inv_hom, Matrix.mul_one]
    _ = _ := by rw [← sq, Matrix.mul_assoc ((s i).hom.op.mat p g),
      ← Matrix.mul_assoc, (s i).hom_inv, Matrix.one_mul]

abbrev faded (w : α → Wrd I) (x : I) (c : α → ℝ) (i) :=
  (w i).bleach x (c i)

variable {x : I} {c : α → ℝ} {s : Cut (Ctrl b.u ℝ)}
  {a : Urn R b B (faded w x c)} {d : Urn R b B (faded v x c)}

lemma Slip.clearBleach (ha : u.Bleaches x c s a) (hd : t.Bleaches x c s d)
    (h : a.Slip d (Panel.safe_beacon x s) F)
    (hu : ∀ i, WW.Uniform (w i) (v i) (F i)) :
    u.Slip t (Panel.safe_beacon x s) F :=
  Shade.of_tints ha hd h (fun i _ _ => (hu i).bleachMat _ _ _ _)

end Urn
end BSD.P4

/-!
# Uniform comparison

We induct on word length, resolving scalar words into rows and
columns through the unit in length zero. To check lifting in
positive length, test only at short beacons on a chosen occupied
axis, and there bleach the letters with greatest cutoff on that
axis. A finite partition is used to make the case decisions.
-/

namespace BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
  {b : Budget α} {B : α → AxBlock ℝ I}
  {w v : α → Wrd I}
  {k l : Letter → ℝ}
  {u : Urn R b B w} {t : Urn R b B v}

namespace Kiln

omit [Finite I] [LinearOrder I] in section

/-- Word is a scalar everywhere. -/
def Cold (w : α → Wrd I) : Prop := ∀ i, (w i).length = 0

/-- Exists axis occupied everywhere. -/
def Hot (w : α → Wrd I) : Prop := ∃ x, ∀ i, x ∈ (w i).axes

lemma heat (w : α → Wrd I) :
    ∃ col : α → Option I, ∀ j, Cold (w ∘ fiberIn col j) ∨ Hot (w ∘ fiberIn col j) := by
  have per i : ∃ j : Option I,
      (j = none → (w i).length = 0) ∧ ∀ x, j = some x → x ∈ (w i).axes := by
    rcases Set.eq_empty_or_nonempty (w i).axes with h|⟨x,h⟩
    · exact ⟨none,fun _ => (w i).axes_empty_iff_short.mp h, by simp⟩
    · exact ⟨some x, by simp, fun y e => (Option.some.inj e) ▸ h⟩
  choose col hc hh using per
  refine ⟨col, ?_⟩
  rintro (_|x)
  · exact .inl fun i => hc i i.property
  · exact .inr ⟨x, fun i => hh i x i.property⟩

structure Peak (b : Budget α) (w : α → Wrd I) (x : I) (c : α → ℝ) : Prop where
  lin : Lin b.u c
  hit (i : α) : (w i).Hit x (c i)
  ceiling (i : α) : (w i).Ceiling x (c i)

lemma Hot.peak (h : Hot w) (hw : WrdCtrl b.u w) : ∃ x c, Peak b w x c :=
  let ⟨x,h⟩ := h
  by
    choose a c hc using fun i => WW.exists_pivot (h i)
    exact ⟨x,c, hw.lin_pivot (x := fun _ => x) (fun i => ⟨_,hc i⟩),
      fun i => (hc i).hit, fun i => (hc i).ceiling⟩

lemma Peak.perm {x c} (h : Peak b w x c) (e : ∀ i, (w i).atoms.Perm (v i).atoms) :
    Peak b v x c :=
  ⟨h.lin, fun i => (WW.hit_perm (e i)).mp (h.hit i),
    fun i => (WW.ceiling_perm (e i)).mp (h.ceiling i)⟩

end
end Kiln

namespace Urn
open Kiln
open scoped _root_.Matrix Kronecker

omit [Finite I] [LinearOrder I] in
lemma kilnColumns (hw : WrdCtrl b.u w) :
    ∃ N : ℕ, ∃ p : Fin N → Board (fun _ => 1) w,
      (∀ j, BoxMat (p j)) ∧ ∀ i, ∑ j, p j i * (p j i)ᵀ = 1 :=
  hw.columns

/-- One-sided uniformity through a scalar family. -/
lemma Uniform.of_cold (hw : WrdCtrl b.u w) (hs : Cold w) (hs' : Cold v)
    (h : u.Uniform (Plain.urn R b B)) (h' : (Plain.urn R b B).Uniform t) :
    u.Uniform t := by
  intro F hu hb
  refine Slip.paints ?_ hu
  obtain ⟨N,p,hp,e⟩ := kilnColumns hw
  let q : Fin N → Board w v := fun j i => (F i * p j i) * (p j i)ᵀ

  have eq : F = ∑ j, q j := by
    funext i
    rw [Finset.sum_apply]
    simp_rw [q, Matrix.mul_assoc]
    rw [← Matrix.mul_sum, e, Matrix.mul_one]
  obtain ⟨_,bound⟩ := hw.card_le
  rw [eq]
  exact Slip.sum (fun j => Slip.mul
    (h'.slip _ (fun i => WW.Uniform.scalar rfl (hs' i) _) (hb.mul (hp j) bound))
    (h.slip _ (fun i => WW.Uniform.scalar (hs i) rfl _) (hp j).transpose))

lemma Uniform.of_patch {κ : Type*} [Finite κ] (col : α → κ)
    (h : ∀ j, ∃ u' t', u.Pulls (fiberIn col j) .rfl u' ∧
      t.Pulls (fiberIn col j) .rfl t' ∧ u'.Uniform t') :
    u.Uniform t := by
  intro F hu hb
  refine Paints.of_patch (openOn_empty _ _ _) col (fun j => ?_)
  obtain ⟨_,_,p,q,h⟩ := h j
  exact ⟨_,_,Panel.safe_nil,p,q,h _ (fun i => hu i) (hb.reindex _)⟩

lemma Uniform.of_peak {x c} (hu : u.Pure k) (ht : t.Pure l) (pk : Peak b w x c)
    (h : ∀ (u' : Urn R b B (faded w x c)) (t' : Urn R b B (faded v x c)),
      u'.Pure k → t'.Pure l → u'.Uniform t') :
    u.Uniform t := by
  intro F e hb
  have pk' := pk.perm (fun i => (e i).perm)
  apply hu.paints_of_beacon ht x pk.lin (hu.ctrl.tab_scale k pk.ceiling)
    (ht.ctrl.tab_scale l pk'.ceiling)

  intro s hs
  obtain ⟨u',pu,a⟩ := hu.bleachHit x pk.lin pk.hit hs
  obtain ⟨t',pt,d⟩ := ht.bleachHit x pk.lin pk'.hit hs
  exact Slip.paints (Slip.clearBleach a d
    ((h u' t' pu pt).slip _ (fun i => (e i).bleach _ _) hb) e) e

namespace Pure

lemma cold (hu : u.Pure k) (ht : t.Pure l) (hs : Cold w) : u.Uniform t := by
  intro F e
  have hs' : Cold v := fun i => (e i).length_eq.symm.trans (hs i)
  exact Uniform.of_cold hu.ctrl hs hs' (hu.scalar hs).1 (ht.scalar hs').2 F e

lemma bounded (hu : u.Pure k) (ht : t.Pure l) (n : ℕ)
    (hn : ∀ i, (w i).length ≤ n) : u.Uniform t := by
  induction n generalizing α with
  | zero => exact hu.cold ht (fun i => Nat.eq_zero_of_le_zero (hn i))
  | succ n ih =>
    obtain ⟨col,dich⟩ := heat w
    apply Uniform.of_patch col
    intro j
    obtain ⟨_,pu,a⟩ := hu.pull (fiberIn col j)
    obtain ⟨_,pt,d⟩ := ht.pull (fiberIn col j)
    refine ⟨_,_,a,d,?_⟩
    rcases dich j with hs|hot
    · exact pu.cold pt hs
    obtain ⟨_,_,pk⟩ := hot.peak pu.ctrl
    exact Uniform.of_peak pu pt pk (fun _ _ pu pt =>
      ih pu pt (fun i => Nat.lt_succ_iff.mp ((pk.hit i).length_lt.trans_le (hn i))))

lemma uniformImpl (hu : u.Pure k) (ht : t.Pure l) : u.Uniform t :=
  hu.ctrl.length_le.elim (hu.bounded ht)

lemma weaveImpl (hu : u.Pure k) (ht : t.Pure l) (e : ∀ i, WW.Weave (w i) (v i)) :
    u.Tints t Panel.safe_nil (fun i => Wash.weave ∅ (e i)) :=
  .of_both
    (hu.uniformImpl ht _ (fun i => (e i).uniform) (.weave e))
    (ht.uniformImpl hu _ (fun i => (e i).symm.uniform) (.weave _))

lemma slip_one (hu : u.Pure k) {t : Urn R b B w} (ht : t.Pure l)
    {P : Panel b I} (hp : P.Safe) : u.Slip t hp 1 :=
  (hu.uniformImpl ht).slip hp (fun _ => WW.Uniform.one _) BoxMat.one

lemma refl (hu : u.Pure k) {t : Urn R b B w} (ht : t.Pure l)
    {P : Panel b I} (hp : P.Safe) {V} (a : OpenOn R B P V) :
    u.Tints t hp (fun i => Wash.refl V (w i)) := by
  apply Tints.of_both
  · exact Paints.of_shade a ((hu.slip_one ht hp).congr (fun _ _ _ => Matrix.castInt_one _))
  · exact Paints.of_shade a ((ht.slip_one hu hp).congr (fun _ _ _ => Matrix.castInt_one _))

lemma bleachesImpl (hu : u.Pure k) (x : I) {c} (hc : Lin b.u c)
    {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val)
    {t : Urn R b B (faded w x c)} (ht : t.Pure l) :
    u.Bleaches x c s t :=
  let ⟨_,p,h⟩ := hu.bleach x hc hs
  (h.trans (p.refl ht _ h.active)).congr (fun _ _ _ => Matrix.one_mul _)

end Pure
end Urn
end BSD.P4

namespace BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World]
  {α I : Type} [Finite I] [LinearOrder I]

namespace Urn

structure Cup (R : Realization) [R.World] (I : Type) [Finite I] [LinearOrder I] (s : Shape) where
  urn {α : Type} (b : Budget α) (B : α → AxBlock ℝ I) :
    Urn R b B (fun _ => .base s)
  frame {α : Type} (b : Budget α) (B : α → AxBlock ℝ I) : (urn b B).Frame 0
  pulls {α β : Type} (b : Budget α) (B : α → AxBlock ℝ I) (r : β → α) :
    (urn b B).Pulls r .rfl (urn (b.comp r) (B ∘ r))
  scalar {α : Type} (b : Budget α) (B : α → AxBlock ℝ I) :
    (urn b B).Uniform (Plain.urn R b B) ∧ (Plain.urn R b B).Uniform (urn b B)

variable {s : Shape} (q : Cup R I s)

inductive Cup.Is  (q : Cup R I s) : Pred R I
  | self {α : Type} (b : Budget α) (B : α → AxBlock ℝ I) : q.Is (q.urn b B)

lemma Cup.pure (b : Budget α) (B : α → AxBlock ℝ I) (k : Letter → ℝ) :
    (q.urn b B).Pure k := by
  refine ⟨q.Is, ?_, .self b B⟩
  rintro _ b B _ _ h
  cases h
  refine ⟨WrdCtrl.const .., q.frame b B, fun _ => q.scalar b B,
    fun r => ⟨_, .self .., q.pulls b B r⟩, ?_⟩

  intro x c _ _ d _
  exact ⟨q.urn b B, .self .., (Tints.refl (q.urn b B) _
    ((Panel.armed_beacon x d).openOn R B)).congr (fun _ _ _ => rfl)⟩

end Urn

namespace Plain
open Urn

variable (R) (b : Budget α) (B : α → AxBlock ℝ I)

lemma uniform : (urn R b B).Uniform (urn R b B) := by
  intro F e hb
  obtain ⟨C,h⟩ := hb
  let col i : Set.Icc (-C) C := ⟨F i () (), abs_le.mp (h i () ())⟩
  refine Paints.of_patch (openOn_empty _ _ _) col (fun z => ?_)
  let r := fiberIn col z
  have he : F ∘ r = (z.val : ℤ) • (1 : Board _ _) := by
    funext i
    ext ⟨⟩ ⟨⟩
    simp
    exact Subtype.ext_iff.mp i.property
  refine ⟨_,_,Panel.safe_nil,urn_pulls R B r .rfl,urn_pulls R B r .rfl, ?_⟩
  refine Slip.paints (F := F ∘ r) ?_ (fun i => e (r i))
  rw [he]
  exact Slip.one.zsmul z.val

lemma pure (k : Letter → ℝ) : (urn R b B).Pure k :=
  Cup.pure ⟨urn R,Plain.frame R,
    fun _ B r => urn_pulls R B r .rfl, fun b B => ⟨uniform R b B,uniform R b B⟩⟩ b B k

end Plain
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
