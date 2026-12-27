module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Identity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Decor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Critical

/-!
# Critical-cell vanishing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

open _root_.HomologicalComplex HomologicalComplex

variable {A : Type*} [Category* A] [Abelian A] {X : Perf C T v u}

section
variable {B : Type*} [Category* B] [Abelian B] (O : A ⥤ B)
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O]
  {K : CochainComplex A ℤ}

lemma pass (h : K.Acyclic) : ((cc O).obj K).Acyclic := fun i =>
  (exactAt_iff_isZero_homology ..).mpr
    ((O.map_isZero (h i).isZero_homology).of_iso (K.mapHomologyIso O i))

lemma of_pass [O.Faithful] (h : ((cc O).obj K).Acyclic) : K.Acyclic := by
  intro i
  have m := (h i).isZero_homology.of_iso (K.mapHomologyIso O i).symm
  rw [exactAt_iff_isZero_homology,IsZero.iff_id_eq_zero]
  apply O.map_injective
  exact m.eq_of_src ..

end

namespace Perf.Player.Record

section
variable {D : X.Player o} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))
variable {σ : State T (o.axes T)} {d : Form} {z : ℝ} {F : List (Edge ℝ)}

private lemma raw {U V}
    (k : ((X.tray o σ []).box (X.pitch σ d)).Critical U V) :
    ((R.deck.v σ).obj.obj d).Acyclic := by
  have h : ((RΓ ((X.W o).XG (.clear _) (X.word σ))).obj (X.pitch σ d)).Acyclic :=
    (k.corners (X.valid_word o σ) (.clear _)).self
  apply of_pass O
  suffices k : ((RΓ (D.model σ)).obj (X.pitch σ d)).Acyclic from
    fun i => (k i).of_iso (R.see σ d).symm
  rw [model,D.paint.pa_def]
  exact fun i => (pass D.paint.obs h i).of_iso ((Sh.RΓpush _ _).app _)

variable (X) in
private lemma critical {V : Set (o.axes T)} (h : Leaf σ d x y)
    (n : (⟨y,h.ymem⟩ : ↥(o.axes T)) ∉ V → d.seam x y ∈ nulls Seam) :
    ((X.tray o σ []).box (X.pitch σ d)).CriticalAt V ⟨x,h.xmem⟩ where
  away := by intro p hp; contradiction
  width := h.width X
  leg := rfl
  margin := h.margin X
  seam j hj := h.seam X j (fun e => n ((Subtype.ext e :
    j = (⟨y,h.ymem⟩ : ↥(o.axes T))) ▸ hj))

lemma single_raw (h : Leaf σ d x y) (n : d.seam x y ∈ nulls Seam) :
    ((R.deck.v σ).obj.obj d).Acyclic :=
  raw R (.one (critical X h (fun _ => n)))

lemma single (h : Leaf σ d x y) (n : d.seam x y ∈ nulls Seam)
    (fr : Forest F) (av : ∀ e ∈ F, x ≠ e.1 ∧ x ≠ e.2) :
    (((R.deck.v σ).slot F).obj d).Acyclic := by
  induction F generalizing d with
  | nil => exact R.single_raw h n
  | cons e F ih =>
    have ses := QSlot.Regular.head ((R.deck.v σ).regular fr)
    rw [List.forall_mem_cons] at av
    have f := (forest_cons.mp fr).2
    apply (ses.ses_app d).les.acyclic₃ (ih h n f av.2)
    have m := (Mute.cut T av.1.1 av.1.2).neg
    rw [sub_eq_add_neg]
    exact ih (h.add m) (by rw [Twist.seam_add,SeamTuple.add_apply,m.seam,add_zero]; exact n) f av.2

lemma double (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z)
    (h : Leaf σ d x y) (k : Leaf σ d z y) :
    ((R.deck.v σ).obj.obj d).Acyclic :=
  raw R (.two (W := X.W o) (r := ⟨y,h.ymem⟩)
    (fun e => xy (congrArg Subtype.val e))
    (fun e => zy (congrArg Subtype.val e))
    (fun e => xz (congrArg Subtype.val e))
    (critical X h (by simp)) (critical X k (by simp)))

/-- Vanish after a full star, away from the given state and other offsets. -/
lemma left_star (sub : T.L ⊆ o.axes T) (hy : y ∈ T.A) (mem : y ∈ o.axes T)
    (avail : ∀ x ∈ T.L, σ.off x ∧ Mute d x) :
    ((R.deck.v σ).obj.obj (d + -(T.scene.div T.L y : Form))).Acyclic := by
  obtain ⟨x,hx,z,hz,ne,mx,mz⟩ := T.good.left.critical hy
  have leaf {x} (hx : x ∈ T.L) (mx : (T.W x y).mass = T.b) :
      Leaf σ (d + -(T.scene.div T.L y : Form)) x y :=
    (Leaf.div_neg hx (Finset.disjoint_left.mp T.trio.la.disjoint hx)
      ⟨T.L_all hx,T.A_all hy,T.trio.la hx hy⟩ mx (avail x hx).1 (sub hx) mem).add_left
        (avail x hx).2
  exact R.double (T.trio.la hx hy).ne (T.trio.la hz hy).ne ne (leaf hx mx) (leaf hz mz)

/-- Vanish after a full star, away from the given state and other offsets. -/
lemma right_star (sub : T.A ⊆ o.axes T) (hy : y ∈ T.B) (mem : y ∈ o.axes T)
    (avail : ∀ x ∈ T.A, σ.off x ∧ Mute d x) :
    ((R.deck.v σ).obj.obj (d + (T.scene.div T.A y : Form))).Acyclic := by
  obtain ⟨x,hx,z,hz,ne,mx,mz⟩ := T.good.right.critical hy
  have leaf {x} (hx : x ∈ T.A) (mx : (T.W x y).mass = T.b) :
      Leaf σ (d + (T.scene.div T.A y : Form)) x y :=
    (Leaf.div_pos hx hx
      ⟨T.A_all hx,T.B_all hy,T.trio.ab hx hy⟩ mx (avail x hx).1 (sub hx) mem).add_left
        (avail x hx).2
  exact R.double (T.trio.ab hx hy).ne (T.trio.ab hz hy).ne ne (leaf hx mx) (leaf hz mz)

end

variable {a i : ℝ}

section
variable {D : X.Player .al} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma quiet_eval : QuasiIso (R.deck.eval.back.hom.app 0) := by
  apply Eval.quasiIso_back
  intro y hy
  refine R.left_star (σ := .vac) T.L_AL hy (T.A_AL hy) ?_
  intro x hx
  exact ⟨trivial,Mute.zero.add (Mute.prev T
    (Finset.disjoint_left.mp T.trio.la.disjoint hx) hy)⟩

end

section
variable {D : X.Player .ba} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma quiet_coeval : QuasiIso (R.deck.coeval.back.hom.app 0) := by
  apply Coeval.quasiIso_back
  intro y hy
  refine R.right_star (σ := .vac) T.A_BA hy (T.B_BA hy) ?_
  intro x hx
  exact ⟨trivial,Mute.zero.add (Mute.prev T
    (Finset.disjoint_left.mp T.trio.ab.disjoint hx) hy).neg⟩

end

variable {D : X.Player .joint} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma quiet_joint {K} (sub : K ⊆ T.posLists) (hi : i ∈ T.B) (hx : x ∈ K) :
    ((R.deck.v (.pos' (sub hx))).obj.obj
      (0 + -(T.scene.prev T.B i : Form) + T.scene.div T.A i + -(T.scene.prev K x : Form))).Acyclic := by
  rw [add_right_comm]
  refine R.right_star T.A_all hi (T.B_all hi) (fun a ha => ?_)
  have np := Finset.disjoint_right.mp T.disjoint ha
  exact ⟨by change a ≠ x; rintro rfl; exact np (sub hx),
    (Mute.zero.add (Mute.prev T (fun k => np (T.B_pos k)) hi).neg).add
      (Mute.prev T (fun k => np (sub k)) hx).neg⟩

lemma quiet : R.deck.triple.Vanish 0 where
  eval hi ha :=
    R.left_star (σ := .pos' (T.B_pos hi)) T.L_all ha (T.A_all ha) (fun _ hx =>
      ⟨(T.trio.lb hx hi).ne,
        (Mute.zero.add (Mute.prev T (Finset.disjoint_left.mp T.trio.lb.disjoint hx) hi).neg).add
          (Mute.prev T (Finset.disjoint_left.mp T.trio.la.disjoint hx) ha)⟩)
  coeval hi hx := R.quiet_joint T.L_pos hi hx
  joint hi hx := R.quiet_joint le_rfl hi hx

end Perf.Player.Record
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
