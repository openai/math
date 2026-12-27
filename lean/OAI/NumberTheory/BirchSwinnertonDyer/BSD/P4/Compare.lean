module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln.Reel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.ScalarOps

/-!
# Growth and blend comparisons through bleaching

Induct on total length. When occupied on a common axis,
pass to beacons and use compatible bleaching resolutions.
In length zero resolve through units. The case decisions
use finite partition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Kiln
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short BSD.Bound Urn

set_option maxHeartbeats 30000

variable {R : Realization} [R.World]
variable {α I J K : Type}
  [Finite I] [LinearOrder I]
  [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {a c : Budget α}
  {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K}
  {w : α → Wrd I} {v : α → Wrd J}

section

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]

/-- Dichotomy: scalar or a common occupied axis. -/
def Ready (w : α → Wrd I) : Prop := Cold w ∨ Hot w

lemma Ready.comp {β} (h : Ready w) (r : β → α) : Ready (w ∘ r) :=
  h.imp (fun g i => g (r i)) (fun ⟨x,g⟩ => ⟨x,fun i => g (r i)⟩)

lemma ready_pair (w : α → Wrd I) (v : α → Wrd J) :
    ∃ col : α → Option I × Option J, ∀ j,
      Ready (w ∘ fiberIn col j) ∧ Ready (v ∘ fiberIn col j) :=
  let ⟨a,h⟩ := heat w
  let ⟨b,k⟩ := heat v
  ⟨fun i => (a i,b i), fun j =>
    ⟨Ready.comp (h j.1) (fun i : {i // (a i,b i) = j} => ⟨i.val,congrArg Prod.fst i.property⟩),
     Ready.comp (k j.2) (fun i : {i // (a i,b i) = j} => ⟨i.val,congrArg Prod.snd i.property⟩)⟩⟩

end

variable {e : I ↪ K} {fee : Letter → ℝ}

section blend

variable {f : J ↪ K}
    {h : ∀ i, (A i).Sub e (C i)} {k : ∀ i, (B i).Sub f (C i)}
    {hd : ∀ i, Disjoint (A i).s (B i).s}
    {u : Urn R a A w} {t : Urn R a B v}
    {z : Urn R a C (fun i => (w i).reaxis e * (v i).reaxis f)}

lemma blend_cold (hu : u.Pure fee) (ht : t.Pure fee) (hz : z.Pure fee)
    (cw : Cold w) (cv : Cold v) :
    u.Blends t e f h k hd z := by
  have ctrl : WrdCtrl a.u ((Yoke.left e f v).obj (fun _ => 1)) :=
    (WrdCtrl.const _ 1).mul (ht.ctrl.reaxis (fun _ => f))
  obtain ⟨_,p⟩ := Urn.Pure.of_scalar_impl R C fee ctrl
    (fun i => by simp [Yoke.left, cv i])
  obtain ⟨_,q⟩ := Urn.Pure.of_scalar_impl R C fee (WrdCtrl.const _ (1 * 1)) (fun _ => rfl)
  refine blends_nil hu ht hz ?_
  refine (Yoke.cool_left.twin (M := .nil) cw hu hz p).blendsLeft Panel.safe_nil arranges_empty ?_
  refine (Yoke.cool_right.twin (M := .nil) cv ht p q).blendsRight Panel.safe_nil arranges_empty ?_
  exact (plain_blends h k hd q).panel _ _ _ arranges_empty

lemma blend_bounded (hu : u.Pure fee) (ht : t.Pure fee) (hz : z.Pure fee)
    (n : ℕ) (hn : ∀ i, (w i).length + (v i).length ≤ n) :
    u.Blends t e f h k hd z := by
  induction n generalizing α with
  | zero =>
    apply blend_cold hu ht hz <;> intro i <;> have := hn i <;> omega
  | succ n ih =>
    obtain ⟨col,ready⟩ := ready_pair w v
    refine Blends.of_patch hu ht hz col fun j => ?_
    let r := fiberIn col j
    obtain ⟨_,pu,a₁⟩ := hu.pull r
    obtain ⟨_,pt,a₂⟩ := ht.pull r
    obtain ⟨_,pz,a₃⟩ := hz.pull r
    let h' := fun i => h (r i)
    let k' := fun i => k (r i)
    let hd' := fun i => hd (r i)
    refine ⟨_,_,_,a₁,a₂,a₃,?_⟩
    rcases (ready j).1.symm with hot|cw
    · obtain ⟨x,l,p⟩ := hot.peak pu.ctrl
      refine Blends.of_beacon_left pu pt pz x p.lin (pu.ctrl.tab_scale fee p.ceiling) ?_
      intro s hs
      obtain ⟨_,_,qu,qz,T⟩ := (Yoke.dries_left h' k' hd').exists_twin .rfl pu pz x p.lin hs
      have arr := arranges_beacon_left R (a.comp r) e f x s
      refine T.blendsLeft Panel.safe_nil arr ((ih qu pt qz ?_).panel _ _ _ arr)
      exact fun i => Nat.lt_succ_iff.mp
        ((Nat.add_lt_add_right (p.hit i).length_lt _).trans_le (hn (r i)))
    rcases (ready j).2 with cv|hot
    · exact blend_cold pu pt pz cw cv
    obtain ⟨x,l,p⟩ := hot.peak pt.ctrl
    refine Blends.of_beacon_right pu pt pz x p.lin (pt.ctrl.tab_scale fee p.ceiling) ?_
    intro s hs
    obtain ⟨_,_,qt,qz,T⟩ := (Yoke.dries_right h' k' hd').exists_twin .rfl pt pz x p.lin hs
    have arr := arranges_beacon_right R (a.comp r) e f x s
    refine T.blendsRight Panel.safe_nil arr ((ih pu qt qz ?_).panel _ _ _ arr)
    exact fun i => Nat.lt_succ_iff.mp
      ((Nat.add_lt_add_left (p.hit i).length_lt _).trans_le (hn (r i)))

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Pure.blends (hu : u.Pure fee) (ht : t.Pure fee) (hz : z.Pure fee) :
    u.Blends t e f h k hd z :=
  let ⟨_,nw⟩ := hu.ctrl.length_le
  let ⟨_,nv⟩ := ht.ctrl.length_le
  blend_bounded hu ht hz _ (fun i => add_le_add (nw i) (nv i))

end blend

section grow
variable {le : a.LinLe c} {h : ∀ i, (A i).Sub e (C i)}
    {u : Urn R a A w} {z : Urn R c C (fun i => (w i).reaxis e)}

lemma plain_grows :
    (Plain.urn R a A).Grows id le e h (Plain.urn R c C) := by
  have p := Plain.urn_pulls R A id le
  have g : (Plain.urn R c A).Grows id .rfl e h (Plain.urn R c C) :=
    ⟨Plain.inflate R c e h, Plain.push_inflate R e h⟩
  exact Grows.after_pulls (r := id) (l := le) (k := .rfl) p g

lemma grows_cold (hu : u.Pure fee) (hz : z.Pure fee) (cw : Cold w) :
    u.Grows id le e h z := by
  refine grows_nil hu hz ?_
  have T := Yoke.cool_grow.twin (e := e) (M := .nil) cw hu hz (Plain.pure R c C fee)
  exact T.grows arranges_nil ((plain_grows (le := le) (h := h)).panel _ _ arranges_nil)

lemma grows_bounded (hu : u.Pure fee) (hz : z.Pure fee)
    (n : ℕ) (hn : ∀ i, (w i).length ≤ n) :
    u.Grows id le e h z := by
  induction n generalizing α with
  | zero => exact grows_cold hu hz (fun i => Nat.eq_zero_of_le_zero (hn i))
  | succ n ih =>
    obtain ⟨col,ready⟩ := heat w
    refine Grows.of_patch hu hz col fun j => ?_
    let r := fiberIn col j
    obtain ⟨_,pu,a₁⟩ := hu.pull r
    obtain ⟨_,pz,a₂⟩ := hz.pull r
    refine ⟨_,_,a₁,a₂,?_⟩
    rcases ready j with cw|hot
    · exact grows_cold pu pz cw
    obtain ⟨x,l,p⟩ := hot.peak pu.ctrl
    refine Grows.of_beacon pu pz x p.lin (pu.ctrl.tab_scale fee p.ceiling) ?_
    intro s hs
    obtain ⟨_,_,qu,qz,T⟩ :=
      Yoke.dries_grow.exists_twin (e := e) (le.comp r) pu pz x p.lin hs
    have arr := arranges_beacon R id (le.comp r) e x s
    refine T.grows arr ((ih qu qz ?_).panel _ _ arr)
    exact fun i => Nat.lt_succ_iff.mp ((p.hit i).length_lt.trans_le (hn (r i)))

end grow

end BSD.P4.Kiln

namespace BSD.P4.Urn.Pure
open P2 Log Short Kiln

variable {R : Realization} [R.World]
    {α β I K : Type} [Finite I] [LinearOrder I] [Finite K] [LinearOrder K]
    {a : Budget α} {c : Budget β} {w : α → Wrd I}
    {A : α → AxBlock ℝ I} {C : β → AxBlock ℝ K}
    {r : β → α} {le : (a.comp r).LinLe c} {e : I ↪ K}
    {h : ∀ i, (A (r i)).Sub e (C i)}
    {fee : Letter → ℝ} {u : Urn R a A w}

lemma grows {z : Urn R c C (fun i => (w (r i)).reaxis e)}
    (hu : u.Pure fee) (hz : z.Pure fee) : u.Grows r le e h z :=
  let ⟨_,pu,p⟩ := hu.pull r
  let ⟨_,n⟩ := pu.ctrl.length_le
  Grows.of_pulls p (grows_bounded pu hz _ n)

lemma pulls {v : Urn R c (A ∘ r) (w ∘ r)}
    (hu : u.Pure fee) (hv : v.Pure fee) : u.Pulls r le v :=
  hv.pulls_of_grows (fun _ => hu.grows)

end BSD.P4.Urn.Pure

/-!
## Catalog assembly

Choose individual urns, preferring the plain one at the unit.
This gives the underlying catalog models; purity comparison
supplies all the extra structure.
-/

namespace BSD.P4.Kiln
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Urn

set_option maxHeartbeats 30000

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
variable {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {a : Budget α} {A : α → AxBlock ℝ I} {w v : α → Wrd I}

structure Pouch (R : Realization) [R.World] (M : ModelPlan) (n : ℕ∞)
    (a : Budget α) (A : α → AxBlock ℝ I) (w : α → Wrd I) where
  X : Room R A (.ord a I)
  scan (hw : M.OK n a A w) : Scan (.ord a I) X (probes R a A w)
  framed (_ : M.OK n a A w) : ∃ m : Profile a.u I, IsFrame m m FrameRule (RΓ X)
  red (hw : M.OK n a A w) (s : Sonde R a A) {m} (h : m ≤ s.n) :
    (scan hw).Red s h (s.sense.red h (w s.i))
  pure (hw : M.OK n a A w) :
    Urn.Pure (w := w) ⟨X,scan hw,framed hw,red hw⟩ M.cost

abbrev pouch (n : ℕ∞) {u : Urn R a A w} (hu : u.Pure M.cost) :
    Pouch R M n a A w :=
  ⟨u.X, fun _ => u.scan, fun _ => u.framed, fun _ => u.red, fun _ => hu⟩

structure Store (R : Realization) [R.World] (M : ModelPlan) (n : ℕ∞) where
  bag {α I : Type} [Finite I] [LinearOrder I] (a : Budget α) (A : α → AxBlock ℝ I)
    (w : α → Wrd I) : Pouch R M n a A w
  unit {α I : Type} [Finite I] [LinearOrder I] (a : Budget α) (A : α → AxBlock ℝ I) :
    bag a A 1 = pouch n (Plain.pure R a A M.cost)

def Stocked (R : Realization) [R.World] (M : ModelPlan) (n : ℕ∞) : Prop :=
  ∀ {α I : Type} [Finite I] [LinearOrder I]
      {a : Budget α} {A : α → AxBlock ℝ I} {w},
      M.OK n a A w → ∃ u : Urn R a A w, u.Pure M.cost

lemma Stocked.select (h : Stocked R M n) (a : Budget α) (A : α → AxBlock ℝ I)
    (w : α → Wrd I) :
    ∃ p : Pouch R M n a A w, w = 1 → p ≍ pouch n (M := M) (Plain.pure R a A M.cost) := by
  by_cases e : w = 1
  · subst w
    exact ⟨_,fun _ => .refl _⟩
  by_cases hw : M.OK n a A w
  · obtain ⟨_,hu⟩ := h hw
    exact ⟨pouch n hu, fun h => (e h).elim⟩
  exact ⟨⟨Plain R a A, fun h => (hw h).elim, fun h => (hw h).elim,
    fun h => (hw h).elim, fun h => (hw h).elim⟩,
    fun h => (e h).elim⟩

lemma Stocked.store (h : Stocked R M n) : Nonempty (Store R M n) :=
  ⟨fun a A w => (h.select a A w).choose,
   fun a A => eq_of_heq ((h.select a A 1).choose_spec rfl)⟩

namespace Store
variable (S : Store R M n)

def models : Catalog.Models R M n where
  X a A w := (S.bag a A w).X
  scan hw := (S.bag _ _ _).scan hw

def urn (hw : M.OK n a A w) : Urn R a A w :=
  ⟨S.models.X a A w,S.models.scan hw,(S.bag ..).framed hw,(S.bag ..).red hw⟩

lemma pure (hw : M.OK n a A w) : (S.urn hw).Pure M.cost :=
  (S.bag ..).pure hw

lemma slot (hw : M.OK n a A w) {P : Panel a I} (hp : P.Safe) :
    (S.models.station a A).Slot P.cuts w :=
  ⟨hw, ((S.urn hw).reg hp).reg, ((S.urn hw).reg hp).sense⟩

lemma uniform (hw : M.OK n a A w) (hv : M.OK n a A v)
    {f : Board w v}
    (hu : ∀ i, WW.Uniform (w i) (v i) (f i)) (hb : BoxMat f) :
    (S.models.station a A).Has [] 0 (fun i => (WAtom.coeff (w i) (v i) (f i)).op) := by
  have p := (S.pure hw).uniformImpl (S.pure hv) f hu hb
  exact Station.has_painted (f := fun i => Brush.uniform ∅ _ (hu i)) .glob rfl
    (S.slot hw Panel.safe_nil) (S.slot hv Panel.safe_nil) (by simp)
    p.active p.run

lemma scalar (a : Budget α) (hA : ∀ i, M.Allows (A i)) :
    ∃ f : Plain R a A ≅ (S.bag a A 1).X, ∀ (s : Sonde R a A) (x : Pt (Plain R a A)),
      (((S.bag a A 1).scan (.one a hA)).test s).pt (x.ap f.hom) = s.scalarTest.pt x := by
  rw [S.unit]
  exact ⟨Iso.refl _, fun s x => congrArg s.scalarTest.pt (Pt.ap_id _)⟩

lemma pulls (hw : M.OK n a A w)
    (r : β → α) {c : Budget β} (le : (a.comp r).LinLe c) :
    (S.urn hw).Pulls r le (S.urn (hw.reindex r le)) :=
  (S.pure _).pulls (S.pure _)

lemma grows (hw : M.OK n a A w)
    (r : β → α) {c : Budget β} (le : (a.comp r).LinLe c) (e : I ↪ K)
    {C : β → AxBlock ℝ K} (h : ∀ i, (A (r i)).Sub e (C i)) (hC : ∀ i, M.Allows (C i)) :
    (S.urn hw).Grows r le e h (S.urn ((hw.reindex r le).reaxis hC (fun _ => e))) :=
  (S.pure _).grows (S.pure _)

lemma blends {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K} {v : α → Wrd J}
    (hw : M.OK n a A w) (hv : M.OK n a B v)
    (e : I ↪ K) (f : J ↪ K) (h : ∀ i, (A i).Sub e (C i)) (k : ∀ i, (B i).Sub f (C i))
    (hd : ∀ i, Disjoint (A i).s (B i).s)
    (hp : M.OK n a C (fun i => (w i).reaxis e * (v i).reaxis f)) :
    (S.urn hw).Blends (S.urn hv) e f h k hd (S.urn hp) :=
  (S.pure _).blends (S.pure _) (S.pure _)

def catalog : Catalog R M n where
  toModels := S.models
  frame hw := (S.pure hw).frame
  gate hw k _ := S.slot hw k.safe
  uniform := S.uniform
  red_test hw s _ hm := ((S.urn hw).red s hm).pt
  scalar a _ h := (S.scalar a h).choose
  scalar_test a _ h := (S.scalar a h).choose_spec
  reindex hw r _ le := (S.pulls hw r le).choose
  reindex_test hw r _ le := (S.pulls hw r le).choose_spec
  grow hw r _ le e _ h hC := (S.grows hw r le e h hC).choose
  grow_test hw r _ le e _ h hC s := ((S.grows hw r le e h hC).choose_spec s).pt
  stack hw hv e f h k hd hp := (S.blends hw hv e f h k hd hp).choose
  stack_test hw hv e f h k hd hp s := ((S.blends hw hv e f h k hd hp).choose_spec s).pt

lemma pure_catalog : S.catalog.Pure :=
  S.pure

end Store

lemma catalog (h : Stocked R M n) : ∃ C : Catalog R M n, C.Pure :=
  let ⟨S⟩ := h.store
  ⟨S.catalog,S.pure_catalog⟩

end BSD.P4.Kiln

end OAI.NumberTheory.BirchSwinnertonDyer
