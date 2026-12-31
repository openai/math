module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Ping
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Channel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Till.Cog

/-!
# Critical readings yield generation and detection
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function DC Studio Scale Studio.Fabric Studio.Fabric.Op

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {I : Batch} {ι J : Type}
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {s t : Set (HD I K)} {d e a r : HD I K}

set_option backward.isDefEq.respectTransparency.types false in
/-- Wallet and real scalar action. -/
structure Dial (F : Fabric R (HD I K)) where
  wallet : Wallet F
  vl : ℝ →+* F.Op F ∅ 0

namespace Dial

variable (D : Dial F)

structure Sound (D : Dial F) (p : Panel K) : Prop extends D.wallet.Valid p where
  pos : F.Pos
  cash {d : HD I K} : Pocket p d → ∀ z : ℝ, D.wallet.cheap d (F.selfRead (D.vl z) d)

def scalar (D : Dial F) (h : F.Pos) (d : HD I K) : ℝ →+* Module.End R (F.W d) :=
  (selfReadRing (h.castEmpty d)).comp D.vl

theorem read (h : F.Pos) (d : HD I K) (z : ℝ) :
    D.scalar h d z = F.selfRead (D.vl z) d :=
  (selfRead_eq (h.castEmpty d) _).symm

/-- A reading of one sample on a pair of anchors; normalizer uniform
in matrix entries. -/
def Close (g : Matrix J ι (F.Op F s r))
    (m : Matrix J ι ℝ) (t : Set (HD I K)) (d : HD I K) : Prop :=
  ∃ (c : F.Covers s t) (h : 0 ≤ r) (n : Module.End R (F.W d)),
    ∀ j i, ∃ v : F.Op F t 0, v.pay h = (g j i).restrict c ∧
      D.wallet.tiny d (F.selfRead v d * n - F.selfRead (D.vl (m j i)) d) ∧
      D.wallet.tiny d (n * F.selfRead v d - F.selfRead (D.vl (m j i)) d)

theorem Close.count {D : Dial F} {g : Matrix J ι (F.Op F s r)} {m}
    (h : D.Close g m t d) {J' ι' : Type} (a : J' → ι' → J) (b : J' → ι' → ι) :
    D.Close (Matrix.of fun j i => g (a j i) (b j i))
      (Matrix.of fun j i => m (a j i) (b j i)) t d := by
  obtain ⟨c,h,n,hg⟩ := h
  exact ⟨c,h,n,fun _ _ => hg _ _⟩

/-- A way to use a generating sample through its critical chart.
`s` is the slot being generated; typically a singleton.
`t` augments it by a passive sampling anchor on the other axis.
`g` is the matrix on the movement seam `a`. Jump from chart `e`
to cohomology at `s`; compare this jump to a fixed one.
-/
def Tune (p : Panel K) (g : Matrix J ι (F.Op F {a} r)) (m : Matrix J ι ℝ)
    {f : HD I K} (ref : F.Bounce s t d e f) : Prop :=
  ∃ (b : HD I K) (u : Set (HD I K)) (k : HD I K)
    (jump : F.Bounce s u d (d+b) k), Pocket p k ∧
    F.Div s u (insert a s) b a ∧
    D.Close g m u k ∧ F.Covers (insert a s) u ∧
    D.wallet.blink f k (ref.jump.trans jump.jump.symm).toLinearMap ∧
    D.wallet.blink k f (jump.jump.trans ref.jump.symm).toLinearMap

variable {D} {p : Panel K}

/-- Extend along the doubled seam itself (above, not on, the cut). -/
def Big (s : Set (HD I K)) {a r : HD I K} (g : F.Op F {a} r) : Prop :=
  ∃ (c : F.Covers (insert (a+a) s) (insert a s)) (ext : F.Op F (insert (a+a) s) r),
    ext.restrict c = g.cut (layer a s)

private theorem feed {f : HD I K} (S : D.Sound p) (ref : F.Bounce s t d e f) (pf : Pocket p f)
    (g : Matrix J ι (F.Op F {a} r)) (m : Matrix J ι ℝ)
    (h : D.Tune p g m ref)
    (big : ∀ j i, Big s (g j i))
    (w : F.Waive (insert a s) r) :
    ∃ fill : F.W f →ₗ[R] (F.slot (insert a s) (d-r+a)).H (1-1),
      ∀ j i, D.wallet.red f (ref.jump.symm.toLinearMap ∘ₗ (g j i).pop s d 1 ∘ₗ fill -
        D.scalar S.pos f (m j i)) := by
  obtain ⟨b,u,k,B,pk,div,⟨_,_,n,close⟩,cover,h₁,h₂⟩ := h
  let into := ref.jump.trans B.jump.symm
  refine ⟨B.launch div w ∘ₗ n ∘ₗ into.toLinearMap, fun j i => ?_⟩
  obtain ⟨v,paid,tiny,-⟩ := close j i
  obtain ⟨_,ext,h⟩ := big j i
  have rel : v.pay w.nonneg = ext.restrict div.doubleL := by
    rw [← Op.restrict_restrict _ div.doubleM cover, h, paid]
    exact (restrict_restrict _ _ _).symm
  rw [read]
  refine (congrArg (D.wallet.red f) ?_).mpr (S.tint pf pk h₁ h₂ tiny)
  apply LinearMap.ext
  intro x

  apply ref.jump.injective
  change ref.jump (ref.jump.symm ((g j i).pop s d 1 (B.launch div w (n (into x)))) -
    F.selfRead _ f x) =
    ref.jump (ref.jump.symm (B.jump
      (F.selfRead v k (n (into x)) - F.selfRead _ k (into x))))
  have fire : (g j i).pop s d 1 (B.launch div w (n (into x))) =
      B.jump (F.selfRead v k (n (into x))) :=
    B.pop_launch div w _ v ext h rel _
  rw [map_sub, ref.jump.apply_symm_apply, ref.jump.apply_symm_apply, map_sub, fire,
    B.jump_op S.pos (D.vl (m j i)), ref.jump_op S.pos]
  rw [show B.jump (into x) = ref.jump x from B.jump.apply_symm_apply _]

variable [Fintype ι] [Fintype J] [DecidableEq J]

/-- Raw marked generation from paid samples. -/
theorem Sound.generate (S : D.Sound p)
    {f : HD I K} (ref : F.Bounce s t d e f) (pf : Pocket p f)
    (g : Matrix J ι (F.Op F {a} r))
    {L : Type} [Fintype L] (m : L → Matrix J ι ℝ) (n : L → Matrix ι J ℝ)
    (right : ∑ l, m l * n l = 1)
    (h : ∀ l, D.Tune p g (m l) ref)
    (big : ∀ j i, Big s (g j i))
    (w : F.Waive (insert a s) r) : Surjective (mpop g s d 1) := by
  intro y
  obtain ⟨x,hx⟩ := (S.till pf).generates (D.scalar S.pos f)
    (by intro z; rw [D.read]; exact S.cash pf _) m n right ref.jump
    (fun j i => (g j i).pop s d 1)
    (fun l => feed S ref pf g (m l) (h l) big w) y
  exact ⟨x, funext (fun i => (mpop_apply ..).trans (hx i))⟩

section

variable {X : Hull E I K} {D : Dial X.F}

/-- Read detector entries from critical chart. -/
def Faces (D : Dial X.F) (g : Matrix ι J (X.F.Op X.F {a} r)) (m : Matrix ι J ℝ)
    (s : Set (HD I K)) (d : HD I K) : Prop :=
  ∃ t, X.F.Covers (insert a s) t ∧ X.F.Waive t r ∧
    Bijective (X.F.castH t d) ∧ D.Close g m t d

/-- Detection on the marked critical slot. -/
theorem Sound.detects (S : D.Sound p)
    (pd : Pocket p d) (bd : Bijective (X.F.castH s d))
    (g : Matrix ι J (X.F.Op X.F {a} r))
    {L : Type} [Fintype L] (m : L → Matrix ι J ℝ) (n : L → Matrix J ι ℝ)
    (left : ∑ l, n l * m l = 1)
    (h : ∀ l, D.Faces g (m l) s d) :
    Injective (X.ping (mcut g (layer a s)) (Set.subset_insert _ _)
      (le_refl (d+r)) 0) := by
  let gm i j := (g i j).cut (layer a s)
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine (S.till pd).detects (D.scalar S.pos d)
    (by intro z; rw [D.read]; exact S.cash pd _) n m left
    (LinearEquiv.ofBijective _ bd)
    (fun i j => ((gm i j).map (le_refl (d+r))).H 0 ∘ₗ (X.F.cut s a d).H 0) ?_ v ?_
  · intro l
    obtain ⟨t,c,w,b,_,_,norm,cl⟩ := h l
    refine ⟨norm ∘ₗ c.scan w b, fun i j => ?_⟩
    obtain ⟨u,pay,-,tiny⟩ := cl i j
    rw [D.read]
    refine (congrArg (D.wallet.red d) ?_).mpr (S.red pd tiny)
    refine congrArg (· - _) ?_
    have eq : u.pay w.nonneg = (gm i j).restrict c := by
      rw [pay]; exact (restrict_restrict _ _ _).symm
    exact LinearMap.ext fun x => congrArg norm (c.scan_op w b _ _ eq x)

  · intro i
    have hi := congrFun hv i
    rw [Hull.ping, LinearMap.comp_apply, mh_apply] at hi
    exact hi

end
end Dial
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
