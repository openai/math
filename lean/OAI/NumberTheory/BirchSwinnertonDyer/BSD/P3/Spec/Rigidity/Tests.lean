module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Decision

/-!
# Elementary tests

Zone test by darkness; leaf test by splitting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSDSpec SAC Laurent Chronicle
open _root_.CategoryTheory CategoryTheory Limits

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S} {A B : Chronicle R W}
    {a b : Shape I} {t : Set W.V} {d e : Chart w I} {r : ℝ}

variable (ha : A.Rules) (hb : B.Rules) {v : W.V}

abbrev wheel (v : W.V) (a : Shape I) : Windmill (.laur v) I := ⟨a,trivial⟩

open Classical in
def mask (q : Question v a) (U : FiniteAb) (x : Paint) : U.obj ⟶ U.obj :=
  if q.ask x then 𝟙 _ else 0

open Classical in
lemma mask_legal (q : Question v a) (U : FiniteAb) :
    (Mode.laur v).Label a.face (mask q U) :=
  label_map (legal q) (fun b => if b then 𝟙 _ else 0)

abbrev project (A : Chronicle R W) (d) (q : Question v a) (U) :
    A.L v d a U ⟶ A.L v d a U :=
  A.act _ d (wheel v a) U U (mask q U)

lemma projects (A : Chronicle R W) (v : W.V) (d a z U) :
    project A d (.root z) U = A.spot v d a U z := rfl

include ha in
lemma project_add (d) (q : Question v a) (U) :
    project A d q U + project A d q.flip U = 𝟙 _ := by
  classical
  have eq : mask q U + mask q.flip U = fun _ => 𝟙 _ := by
    funext x
    by_cases h : q.ask x <;> simp [mask,flip_ask,h]
  unfold project
  rw [← ha.actions.add _ _ _ _ _ _ _ (mask_legal q U) (mask_legal q.flip U),
    eq, ha.actions.const, ha.functorial.map_id]

section Zone

include ha in
lemma spot_add (v : W.V) (d a U z) :
    A.spot v d a U z + A.spot v d a U zᶜ = 𝟙 _ :=
  project_add ha d (.root z) U

/-- Discrepancy. -/
def diff (v : W.V) (d a U) (z : Zone (W.ref v)) : A.L v d a U ⟶ B.L v d a U :=
  lau ha hb v d a U ≫ B.spot v d a U z - A.spot v d a U z ≫ lau ha hb v d a U

variable (v : W.V) (d : Chart w I) (a : Shape I) (U : FiniteAb)
    (z : Zone (W.ref v)) (k : ℝ)

lemma diff_neg :
    diff ha hb v d a U z = -diff ha hb v d a U zᶜ := by
  unfold diff
  rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm,
    ← Preadditive.comp_add, ← Preadditive.add_comp,
    spot_add ha, spot_add hb, Category.comp_id, Category.id_comp, sub_self]

lemma pull_sub {X Y : P.Δ} {C : Subobject X} {D : Subobject Y} {f g : X ⟶ Y}
    (hf : C ≤ D.pull f) (hg : C ≤ D.pull g) : C ≤ D.pull (f - g) := by
  rw [sub_eq_add_neg]
  exact (le_inf hf (by rw [Subobject.pull_neg]; exact hg)).trans
    (Subobject.inf_le_pull_add ..)

lemma diff_inf :
    A.depth v d a U k ≤ (B.depth v d a U k).pull (diff ha hb v d a U z) := by
  apply pull_sub
  · rw [Subobject.pull_comp, ← lau_depth ha hb]
    exact Subobject.pull_mono _ (hb.darkness v d a U k z).preserves
  · rw [Subobject.pull_comp, lau_depth]
    exact (ha.darkness v d a U k z).preserves

lemma diff_dark {s} (hs : 0 ≤ s) (h : d ≤ e)
    (pin : Shift d e a.root (s • W.pin v z)) :
    A.depth v d a U k ≤ ((B.depth v e a U (k+s)).pull (B.rise (.laur v) h a U)).pull
      (diff ha hb v d a U z) := by
  apply pull_sub
  · rw [Subobject.pull_comp, ← lau_depth ha hb]
    apply Subobject.pull_mono
    rw [← Subobject.pull_comp]
    exact (hb.darkness v d a U k z).dark s e h hs pin
  · have sq : lau ha hb v d a U ≫ B.rise (.laur v) h a U =
        A.rise (.laur v) h a U ≫ lau ha hb v e a U := lau_move ..
    rw [← Subobject.pull_comp, Category.assoc, sq, ← Category.assoc,
        Subobject.pull_comp, lau_depth]
    exact (ha.darkness v d a U k z).dark s e h hs pin

lemma diff_joint {s} (hs : 0 ≤ s) :
    A.depth v d a U k ≤ (B.depth v d a U (k+s)).pull (diff ha hb v d a U z) := by
  obtain ⟨e,p⟩ := exists_pin ha d a.root v z hs
  obtain ⟨g,q⟩ := exists_pin ha d a.root v zᶜ hs
  apply le_trans _ (Subobject.pull_mono _ ((hb.darkness v d a U k z).joint
    s e g (le_pin hs p) (le_pin hs q) hs p q))
  rw [Subobject.pull_inf, Subobject.pull_inf]
  refine le_inf (le_inf (diff_inf ..) (diff_dark ha hb _ _ _ _ _ _ hs _ p)) ?_
  rw [diff_neg, Subobject.pull_neg]
  exact diff_dark ha hb _ _ _ _ _ _ hs _ q

lemma diff_zero : diff ha hb v d a U z = 0 := by
  apply separate (hb.completion.complete v d a U)
  intro l
  rw [zero_comp, ← Subobject.kernel_eq_top_iff, ← Subobject.pull_bot,
    Subobject.pull_comp, Subobject.pull_proj_bot]
  apply (ha.completion.complete v d a U).exhaust
  intro k
  rcases le_total k l with le|le
  · simpa using diff_joint ha hb v d a U z k (sub_nonneg.mpr le)
  · exact ((ha.completion.complete v d a U).anti le).trans (diff_inf ..)

end Zone

section Leaves

variable (d : Chart w I) (q : Question v a) (U : FiniteAb)

include ha in
@[reassoc]
lemma project_restrict (l : a ≤ b) (c : U.obj ⟶ U.obj)
    (h : ∀ x, b.Good x → mask q U x = c) :
    project A d q U ≫ A.move le_rfl le_rfl l U =
      A.move le_rfl le_rfl l U ≫ A.map (.laur v) d b U U c := by
  unfold project
  rw [ha.actions.commute (wheel v a) (wheel v b) le_rfl (le_refl d) l
      U U _ (mask_legal q U),
    ha.actions.congr _ d (wheel v b) U U _ _
      (label_shape (mask_legal q U) l) (label_const c) h,
    ha.actions.const]

lemma restrict_eq (l : a ≤ b) (c : U.obj ⟶ U.obj)
    (h : ∀ x, b.Good x → mask q U x = c) :
    (lau ha hb v d a U ≫ project B d q U) ≫ B.move le_rfl le_rfl l U =
      (project A d q U ≫ lau ha hb v d a U) ≫ B.move le_rfl le_rfl l U := by
  rw [Category.assoc, Category.assoc, project_restrict hb d q U l c h,
    lau_move, project_restrict_assoc ha d q U l c h,
    lau_move_assoc, lau_map]

end Leaves

lemma pair_ext {X Y Z T : P.Δ} {l : X ⟶ Y} {r : X ⟶ Z} {f g : T ⟶ X}
    (iso : IsIso (prod.lift l r))
    (hl : f ≫ l = g ≫ l) (hr : f ≫ r = g ≫ r) : f = g := by
  rw [← cancel_mono (prod.lift l r)]
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, prod.lift_fst, hl]
  · rw [Category.assoc, Category.assoc, prod.lift_snd, hr]

lemma lau_project (d) (q : Question v a) (U : FiniteAb) :
    lau ha hb v d a U ≫ project B d q U =
      project A d q U ≫ lau ha hb v d a U := by
  cases q with
  | root z =>
    rw [projects, projects]
    exact sub_eq_zero.mp (diff_zero ha hb v d a U z)
  | leaf i hi p lc =>
    classical
    obtain ⟨b,c,l,r,on,off,iso⟩ := hb.splitting a i hi p lc v d U
    apply pair_ext iso
    · exact restrict_eq ha hb d _ U l (𝟙 _) (fun x hx => _root_.ite_eq_left (on x hx))
    · exact restrict_eq ha hb d _ U r 0 (fun x hx => _root_.ite_eq_right (off x hx))

/-! ## All labels -/

def Compatible (v : W.V) (d : Chart w I) (a : Shape I) (U V : FiniteAb)
    (f : Paint → (U.obj ⟶ V.obj)) : Prop :=
  (Mode.laur v).Label a.face f ∧
    lau ha hb v d a U ≫ B.act _ d (wheel v a) U V f =
      A.act _ d (wheel v a) U V f ≫ lau ha hb v d a V

variable (v : W.V) (d : Chart w I) (a : Shape I) (U V : FiniteAb)

lemma compat_const (c) : Compatible ha hb v d a U V (fun _ => c) := by
  refine ⟨label_const _, ?_⟩
  rw [ha.actions.const, hb.actions.const]
  exact lau_map ..

lemma compat_mask (q : Question v a) : Compatible ha hb v d a U U (mask q U) :=
  ⟨mask_legal .., lau_project ..⟩

variable {ha hb v d a U V}

lemma Compatible.add {f g}
    (hf : Compatible ha hb v d a U V f) (hg : Compatible ha hb v d a U V g) :
    Compatible ha hb v d a U V (f + g) := by
  refine ⟨label_pair hf.1 hg.1 (· + ·), ?_⟩
  rw [ha.actions.add _ d (wheel v a) U V _ _ hf.1 hg.1,
      hb.actions.add _ d (wheel v a) U V _ _ hf.1 hg.1,
      Preadditive.add_comp, Preadditive.comp_add, hf.2, hg.2]

lemma Compatible.comp {Y f g}
    (hf : Compatible ha hb v d a U V f) (hg : Compatible ha hb v d a V Y g) :
    Compatible ha hb v d a U Y (fun x => f x ≫ g x) := by
  refine ⟨label_pair hf.1 hg.1 (· ≫ ·), ?_⟩
  rw [← ha.actions.comp _ d (wheel v a) U V Y _ _ hf.1 hg.1,
      ← hb.actions.comp _ d (wheel v a) U V Y _ _ hf.1 hg.1,
      ← Category.assoc, hf.2, Category.assoc, hg.2, Category.assoc]

variable (ha hb)

lemma compatible {f} (hf : (Mode.laur v).Label a.face f) :
    Compatible ha hb v d a U V f := by
  classical
  have : Nonempty (U.obj ⟶ V.obj) := ⟨0⟩
  refine label_tree hf (Compatible ha hb v d a U V) (compat_const ha hb v d a U V) ?_
  intro q g h hg hh
  have eq : (fun x => if q.ask x then g x else h x) =
      (fun x => mask q U x ≫ g x) + (fun x => mask q.flip U x ≫ h x) := by
    funext x
    by_cases t : q.ask x <;> simp [mask, flip_ask, t]
  rw [eq]
  exact ((compat_mask ha hb v d a U q).comp hg).add
    ((compat_mask ha hb v d a U q.flip).comp hh)

include ha in
@[reassoc]
lemma act_expand (v : W.V) (d) (s : Windmill (Mode.glob (W := W)) I) (U V f)
    (hf : (Mode.glob (W := W)).Label s.val.face f) :
    A.act .glob d s U V f ≫ A.expand v d s.val V =
      A.expand v d s.val U ≫ A.act _ d (wheel v s.val) U V f :=
  ha.actions.commute s (wheel v s.val) (Mode.toLaur v) (le_refl d) le_rfl U V f hf

lemma both_act (m d) (s : Windmill m I) (U V f) (hf : m.Label s.val.face f) :
    both ha hb m d s.val U ≫ B.act m d s U V f =
      A.act m d s U V f ≫ both ha hb m d s.val V := by
  cases m with
  | laur => exact (compatible ha hb hf).2
  | glob =>
    obtain ⟨v,_⟩ := ha.two
    have := hb.completion.mono v d s.val V
    have sq := (compatible ha hb (d := d) (U := U) (V := V) (label_to_laur v hf)).2
    rw [both, ← cancel_mono (B.expand v d s.val V),
        Category.assoc, Category.assoc, act_expand hb v d s U V f hf,
        ← expand_lau, act_expand_assoc ha v d s U V f hf,
        ← sq, expand_lau_assoc]

lemma compares : Compares (both ha hb) where
  iso := both_iso ha hb
  move := both_move ha hb
  map := both_map ha hb
  act := both_act ha hb
  tap := both_tap ha hb
  depth v d a U k := lau_depth ha hb v d a U k

include ha hb in
lemma actual : ∃! f : Maps A B, Compares f :=
  ⟨_, compares ha hb, both_unique ha hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity
