module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Const
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair.RPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Quotient
public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES.RClosed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CountableRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolvent.Resolvent

/-!
# One-step wedge sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace GM

open Topology Sheaf Function

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : CMap Y X} {g : CMap Z Y} {A : Sheaf X} {B : Sheaf Y}

/-- A short exact sequence with kernel the shifted quotient. -/
structure Wing (A : Sheaf X) [∀ x, Module ℂ (A.stalk x)] where
  Q : Sheaf X
  [module : ∀ x, Module ℂ (Q.stalk x)]
  [linear : Q.Linear ℂ]
  π : A.Hom Q
  μ : Q.Hom A 1
  lin_π : π.Linear ℂ
  lin_μ : μ.Linear ℂ
  ses : ClosedSES μ π

attribute [instance] Wing.module Wing.linear

variable [∀ x, Module ℂ (A.stalk x)] [∀ y, Module ℂ (B.stalk y)]

namespace Wing

variable (w : Wing A) (w' : Wing B)

/-- Wedge operator. -/
def op : A.Hom A 1 := w.μ.composeRight w.π

theorem exact_op (x) : Exact (w.op x) (w.op x) := by
  intro a
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := (w.ses.exact x a).mp ((map_eq_zero_iff _ (w.ses.inj x)).mp h)
    obtain ⟨c,rfl⟩ := w.ses.surj x b
    exact ⟨c, rfl⟩
  · rintro ⟨b,rfl⟩
    change w.μ x (w.π x (w.μ x (w.π x b))) = 0
    rw [w.ses.zero, map_zero]

theorem π_eq_zero {x a} : w.π x a = 0 ↔ w.op x a = 0 :=
  (map_eq_zero_iff _ (w.ses.inj x)).symm

theorem π_op (x a) : w.π x (w.op x a) = 0 := w.ses.zero x _

section Desc

omit [∀ y, Module ℂ (B.stalk y)] in
section

def desc {i} (u : A.Map f B i) (h : ∀ y a, u y (w.op (f y) a) = 0) :
    w.Q.Map f B i :=
  w.π.desc u w.ses.surjective fun y a e => by
    obtain ⟨b,rfl⟩ := (w.exact_op _ a).mp (w.π_eq_zero.mp e)
    exact h y b

theorem desc_π {i} (u : A.Map f B i) (h) (y a) :
    w.desc u h y (w.π (f y) a) = u y a := w.π.desc_apply ..

end

theorem lin_desc {i} {u : A.Map f B i} (hu : u.Linear ℂ) (h) :
    (w.desc u h).Linear ℂ := by
  intro y c b
  obtain ⟨a,rfl⟩ := w.ses.surj (f y) b
  rw [← w.lin_π.map_smul, desc_π, desc_π, hu.map_smul]
  rfl

end Desc

section Map

variable (u : A.Map f B)
  (h : ∀ y a, u y (w.op (f y) a) = w'.op y (u y a))
include h

def map : w.Q.Map f w'.Q :=
  w.desc (w'.π.composeRight u) fun y a =>
    show w'.π y (u y (w.op (f y) a)) = 0 by rw [h, w'.π_op]

lemma map_π (y a) : w.map w' u h y (w.π (f y) a) = w'.π y (u y a) :=
  w.desc_π (w'.π.composeRight u) _ y a

lemma μ_map (y a) : w'.μ y (w.map w' u h y a) = u y (w.μ (f y) a) := by
  obtain ⟨b,rfl⟩ := w.ses.surj _ a
  rw [map_π]
  exact (h y b).symm

lemma lin_map (hu : u.Linear ℂ) : (w.map w' u h).Linear ℂ :=
  w.lin_desc (w'.lin_π.composeRight hu) _

end Map

@[instance_reducible] def pull (f : CMap Y X) : Wing (A.pull f) where
  Q := w.Q.pull f
  π := w.π.pull f
  μ := w.μ.pull f
  lin_π := w.lin_π.pull f
  lin_μ := w.lin_μ.pull f
  ses :=
    { closed := .id
      inj := fun _ => w.ses.inj _
      miss := fun y hy => (hy ⟨y,rfl⟩).elim
      exact := fun _ => w.ses.exact _
      surj := fun _ => w.ses.surj _ }

theorem exists_wing [A.Linear ℂ] {m : A.Hom A 1} (l : m.Linear ℂ)
    (h : ∀ x, Exact (m x) (m x)) : ∃ w : Wing A, w.op = m := by
  let s := m.range
  have : s.Linear ℂ := l.linear_range
  let μ := s.liftQ m fun x a => (h x a).mpr
  have μmk (x a) : μ x (s.mkQ x a) = m x a := s.liftQ_mkQ ..
  have ses : ClosedSES μ s.mkQ :=
    { closed := .id
      miss := fun x hx => (hx ⟨x,rfl⟩).elim
      surj := s.surjective_mkQ
      inj := fun x => by
        apply (injective_iff_map_eq_zero _).mpr
        intro b e
        obtain ⟨a,rfl⟩ := s.surjective_mkQ x b
        rw [μmk] at e
        exact s.mkQ_eq_zero.mpr ((h x a).mp e)
      exact := fun x a => by
        rw [s.mkQ_eq_zero]
        constructor
        · rintro ⟨b,rfl⟩
          exact ⟨_,μmk x b⟩
        · rintro ⟨b,rfl⟩
          obtain ⟨a,rfl⟩ := s.surjective_mkQ x b
          exact ⟨_,(μmk x a).symm⟩ }
  refine ⟨{ Q := _, π := s.mkQ, μ := μ, lin_π := s.mkQ_linear ℂ,
            lin_μ := l.liftQ _ _, ses := ses }, ?_⟩
  ext x a
  exact μmk x a

end Wing

section action
variable [A.Linear ℂ]

def act (s : A.Γ) (x : (constant X ℂ).RΓ) : A.RΓ :=
  (A.smulPair ℂ).flip.RΓ (A.η.Γ s) x

theorem d_act (s : A.Γ) {x} (hx : (constant X ℂ).RΓ.Cycle x) :
    A.RΓ.d (act s x) = act (A.Γ.d s) x := by
  rw [act, DG.Pair.d_apply, hx, map_zero, add_zero, act, DG.Hom.d_apply₀]

private theorem smul_flip (x : X) (a : A.stalk x) (c) :
    (A.smulPair ℂ).flip x a c = (c:ℂ) • a :=
  DG.Pair.flip_right _ (constant_deg c) _

theorem act_eq {i s} (hs : A.Γ.Deg i s) (cs) (x) :
    act s x = (A.point ℂ s hs cs).RΓ x := by
  have e : A.point ℂ s hs cs = (A.smulPair ℂ).flip.left s hs cs := by
    ext y c
    rw [point_apply]
    exact (smul_flip y (s y) c).symm
  rw [e, Pair.RΓ_left]
  rfl

theorem map_act {B : Sheaf X} [∀ x, Module ℂ (B.stalk x)] [B.Linear ℂ]
    {i} {u : A.Hom B i} (l : u.Linear ℂ) (s x) :
    u.RΓ (act s x) = act (u.Γ s) x := by
  rw [act, act,
    Pair.RΓ_natural _ (B.smulPair ℂ).flip u (constant X ℂ).id u (add_zero _)]
  · rw [DG.par_zero, u.RΓ_η, Map.RΓ_id]
    rfl
  · intro y a c
    rw [smul_flip, smul_flip]
    exact l.map_smul ..

end action

namespace Wing

variable (w : Wing A)

/-- A section horizontal in fiber directions, with its base derivative. -/
structure Flux where
  s : A.Γ
  deg : A.Γ.Deg 0 s
  ds : A.Γ
  deg' : A.Γ.Deg 0 ds
  d_eq : A.Γ.d s = w.op.Γ ds

namespace Flux

variable {w} (v : w.Flux)

lemma cycle : w.Q.Γ.Cycle (w.π.Γ v.s) := by
  unfold DG.Cycle
  rw [DG.Hom.d_apply₀, v.d_eq]
  ext x
  exact w.π_op x _

lemma cycle' : w.Q.Γ.Cycle (w.π.Γ v.ds) := by
  apply w.ses.injective.Γ
  rw [DG.Hom.map_d, map_zero, show w.μ.Γ (w.π.Γ v.ds) = A.Γ.d v.s from v.d_eq.symm]
  simp

def value : (constant X ℂ).Hom w.Q :=
  w.Q.point ℂ _ (w.π.Γ.deg₀ v.deg) v.cycle

def rate : (constant X ℂ).Hom w.Q :=
  w.Q.point ℂ _ (w.π.Γ.deg₀ v.deg') v.cycle'

lemma value_apply (x : X) (c : ℂ) : v.value x c = (c:ℂ) • w.π x (v.s x) :=
  w.Q.point_apply ..

lemma rate_apply (x : X) (c : ℂ) : v.rate x c = (c:ℂ) • w.π x (v.ds x) :=
  w.Q.point_apply ..

lemma act_lifts [A.Linear ℂ] (x) (hx : (constant X ℂ).RΓ.Cycle x) :
    w.π.RΓ (act v.s x) = v.value.RΓ x ∧
    A.RΓ.d (act v.s x) = w.μ.RΓ (v.rate.RΓ x) := by
  constructor
  · rw [map_act w.lin_π]
    exact act_eq _ _ _
  · rw [d_act _ hx, v.d_eq, rate, ← act_eq, map_act w.lin_μ]
    rfl

end Flux

end Wing

end GM
end BSD.Plate

/-! ## Connecting maps and the Griffiths shift -/

namespace BSD.Plate

namespace GM
open Sheaf Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : CMap Y X}

section Boundary

variable {A B C : Sheaf X} {i : A.Hom B 1} {p : B.Hom C}
  (s : ClosedSES i p)

/-- Shift-cancelled connecting map. -/
def jump : C.RΓ.H.Hom A.RΓ.H :=
  (A.RΓ.lower 1).H.compose s.RΓLeft.δ

lemma jump_iff {x z} (hz : C.RΓ.Cycle z) (hx : A.RΓ.Cycle x) :
    jump s (C.RΓ.cl z hz) = A.RΓ.cl x hx ↔
      ∃ y, p.RΓ y = z ∧ i.RΓ x = B.RΓ.d y := by
  let hx' := (A.RΓ.raiser 1).cycle hx
  have e : A.RΓ.cl x hx = (A.RΓ.lower 1).H ((A.RΓ.raise 1).cl x hx') := by
    rw [DG.Hom.H_cl]; rfl
  change (A.RΓ.lower 1).H (s.RΓLeft.δ _) = _ ↔ _
  rw [e, (A.RΓ.qi_lower 1).1.eq_iff]
  exact s.RΓLeft.δ_eq_iff hz hx'

lemma natural_jump {A' B' C' : Sheaf Y} {i' : A'.Hom B' 1} {p' : B'.Hom C'}
    (t : ClosedSES i' p') (u : A.Map f A') (v : B.Map f B') (w : C.Map f C')
    (h : ∀ y a, i' y (u y a) = v y (i (f y) a))
    (g : ∀ y a, p' y (v y a) = w y (p (f y) a)) (z) :
    jump t (w.RΓ.H z) = u.RΓ.H (jump s z) := by
  obtain ⟨z,hz,rfl⟩ := DG.exists_cl _ z
  obtain ⟨x,hx,e⟩ := DG.exists_cl _ (jump s (C.RΓ.cl z hz))
  obtain ⟨y,ey,dy⟩ := (jump_iff ..).mp e.symm
  rw [← e, DG.Hom.H_cl, DG.Hom.H_cl, jump_iff]
  exact ⟨v.RΓ y,
    (Map.RΓ_square g y).trans (congrArg _ ey),
    (Map.RΓ_square h x).trans ((congrArg _ dy).trans (v.RΓ.d_apply₀ y).symm)⟩

variable [∀ x, Module ℂ (A.stalk x)] [A.Linear ℂ]
    [∀ x, Module ℂ (B.stalk x)] [B.Linear ℂ]
    [∀ x, Module ℂ (C.stalk x)] [C.Linear ℂ]

include s in
lemma countable_left (il : i.Linear ℂ) (pl : p.Linear ℂ)
    (b : CountableRank ℂ B.RΓ.H) (c : CountableRank ℂ C.RΓ.H) :
    CountableRank ℂ A.RΓ.H :=
  (CountableRank.raise_H 1).mp
    (s.RΓLeft.triangle.countableRank_left il.RΓ pl.RΓ b c)

end Boundary

variable {A : Sheaf X} {A' : Sheaf Y} [∀ x, Module ℂ (A.stalk x)]
    [∀ y, Module ℂ (A'.stalk y)]

namespace Wing

variable (w : Wing A)

/-- Connection. -/
def δ : w.Q.RΓ.H.Hom w.Q.RΓ.H :=
  jump w.ses

lemma δ_map (w' : Wing A') (u : A.Map f A') (h) (x) :
    w'.δ ((w.map w' u h).RΓ.H x) = (w.map w' u h).RΓ.H (w.δ x) :=
  natural_jump w.ses w'.ses _ u _ (w.μ_map w' u h)
    (fun y a => (w.map_π w' u h y a).symm) x

lemma δ_pull (f : CMap Y X) (x) :
    (w.pull f).δ ((w.Q.toPull f).RΓ.H x) = (w.Q.toPull f).RΓ.H (w.δ x) :=
  natural_jump w.ses (w.pull f).ses (w.Q.toPull f) (A.toPull f) (w.Q.toPull f)
    (fun _ _ => rfl) (fun _ _ => rfl) x

lemma Flux.δ_value [A.Linear ℂ] {w : Wing A} (v : w.Flux) (x) :
    w.δ (v.value.RΓ.H x) = v.rate.RΓ.H x := by
  obtain ⟨x,hx,rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl, DG.Hom.H_cl, δ, jump_iff]
  exact ⟨_, (v.act_lifts x hx).1, (v.act_lifts x hx).2.symm⟩

lemma tail_ses (p : ℤ) :
    ClosedSES (w.μ.tailMap (p-1) p (by omega)) (w.π.tail p) :=
  w.ses.tailMap _ _ _ (by omega) (add_zero p)

def δTail (p : ℤ) :
    (w.Q.tail p).sheaf.RΓ.H.Hom (w.Q.tail (p-1)).sheaf.RΓ.H :=
  jump (w.tail_ses p)

lemma δ_tail (p x) :
    w.δ ((w.Q.tail p).ι.RΓ.H x) = (w.Q.tail (p-1)).ι.RΓ.H (w.δTail p x) :=
  natural_jump (w.tail_ses p) w.ses (w.Q.tail (p-1)).ι (A.tail p).ι (w.Q.tail p).ι
    (fun _ _ => rfl) (fun _ _ => rfl) x

lemma countable_tail [A.Linear ℂ] {n : ℤ} (hn : A.LE n)
    (c : ∀ p, CountableRank ℂ (A.tail p).sheaf.RΓ.H) (p) :
    CountableRank ℂ (w.Q.tail p).sheaf.RΓ.H := by
  have high (p : ℤ) (hp : n < p) : CountableRank ℂ (w.Q.tail p).sheaf.RΓ.H := by
    have triv (x) (a : (A.tail p).sheaf.stalk x) : a.val = 0 := by
      have h := a.prop
      have b : A.tail p = ⊥ := tail_eq_bot.mpr (hn.mono (by omega))
      exact b.le x h
    have bij : (w.π.tail p).Bijective := fun x =>
      ⟨fun {a b} _ => Sub.stalk_ext ((triv x a).trans (triv x b).symm),
        (w.tail_ses p).surj x⟩
    exact (CountableRank.iff_QI (w.lin_π.tail p).RΓ
      (DG.Hom.qi_of_bijective _ bij.RΓ)).mp (c p)
  induction p using Int.inductionOn' (b:=n+1) with
  | zero => exact high (n+1) (by omega)
  | succ p hp _ => exact high (p+1) (by omega)
  | pred p hp ih =>
    exact countable_left (w.tail_ses p) (w.lin_μ.tailMap _ _ _) (w.lin_π.tail p) (c p) ih

end Wing

section Specialization

variable [A.Linear ℂ] {B : Sheaf Y}

/-- Geometric specialization sequence, allowing the special fiber to live
on a closed subspace. -/
def Spec (T : A.Hom A) (b : ℂ) (e : A.Map f B) : Prop :=
  ClosedSES (T - b • A.id) e

namespace Spec

variable {T : A.Hom A} {b : ℂ} {e : A.Map f B}
  (s : Spec T b e)

def Bad (T : A.Hom A) : Set ℂ :=
  {b | ¬ Injective (T.RΓ.H - b • A.RΓ.H.id)}

lemma countable_bad (c : CountableRank ℂ A.RΓ.H) (l : T.Linear ℂ) :
    (Bad T).Countable :=
  Resolvent.countable_not_injective c l.RΓ.H.map

include s

lemma triangle : DG.SES (T.RΓ - b • A.RΓ.id) e.RΓ := by
  have h := ClosedSES.RΓZero s
  rwa [Map.RΓ_sub, Map.RΓ_smul, Map.RΓ_id] at h

lemma exact : Exact (T.RΓ.H - b • A.RΓ.H.id) e.RΓ.H := by
  rw [← DG.Hom.H_id, ← DG.Hom.H_smul, ← DG.Hom.H_sub]
  exact s.triangle.les.middle

lemma surjective (hb : b ∉ Bad T) : Surjective e.RΓ.H := by
  have inj : Injective (T.RΓ - b • A.RΓ.id).H := by
    rw [DG.Hom.H_sub, DG.Hom.H_smul, DG.Hom.H_id]
    exact not_not.mp hb
  intro x
  apply (s.triangle.les.right x).mp
  apply inj
  rw [map_zero]
  exact (s.triangle.les.left _).mpr ⟨_,rfl⟩

lemma eigen [∀ y, Module ℂ (B.stalk y)] [B.Linear ℂ] (l : e.Linear ℂ)
    (x) : e.RΓ.H (T.RΓ.H x) = b • e.RΓ.H x := by
  have h : e.RΓ.H (T.RΓ.H x - b • x) = 0 := (s.exact _).mpr ⟨x,rfl⟩
  rwa [map_sub, l.RΓ.H.map_smul, sub_eq_zero] at h

lemma tail (p : ℤ) : Spec (T.tail p) b (e.tail p) := by
  have eq : T.tail p - b • (A.tail p).sheaf.id = (T - b • A.id).tail p := by
    ext
    rfl
  rw [Spec, eq]
  exact ClosedSES.tailMap s p p p (add_zero p) (add_zero p)

end Spec

end Specialization

end GM
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
