module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ProdLoc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.SkyInjective

/-!
# Construction of termwise injective resolutions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

namespace Backend

variable {X : Land}

/-- Resolution by columns. Horizontal differential, horizontal exactness.
We absorb column shifts in `I n`; the horizontal differential thus has
degree one and anticommutes with the internal differential. -/
structure Columns (A : Box X) where
  I : ℕ → Box X
  inj (n) : (I n).Inj
  ge {i} : A.RawGE i → ∀ n, (I n).RawGE (i+n)
  u : A.raw (I 0)
  d (n) : (I n).raw (I (n+1))
  cu : u.Closed 0
  cd (n) : (d n).Closed 1
  mono : u.Monic
  exact_u : u.Exact (d 0)
  exact_d (n) : (d n).Exact (d (n+1))

private structure Arr (X : Land) where
  src : Box X
  tgt : Box X
  f : src.raw tgt
  closed : ∃ k, f.Closed k
  inj : tgt.Inj

/-- Extend a horizontal arrow by embedding its cokernel into an injective
column (after raising by one). -/
private theorem step (a : Arr X) :
    ∃ (J : Box X) (g : a.tgt.raw J), g.Closed 1 ∧ J.Inj ∧ a.f.Exact g ∧
      ∀ i, a.tgt.RawGE i → J.RawGE (i+1) := by
  obtain ⟨k,h⟩ := a.closed
  let S := h.range
  obtain ⟨J,e,inj,m,c,b⟩ := exists_into_inj (S.quot.raise 1)
  refine ⟨J, (e.comp (S.quot.raiser 1)).comp S.π,
    (c.comp_left (closed_raiser ..)).comp_right S.closed_π,
    inj, ?_, fun _ t => b ((t.quot S).raise 1)⟩
  intro x y
  change e x (S.π x y) = 0 ↔ _
  rw [← map_zero (e x), (m x).eq_iff]
  exact h.exact_range x y

theorem columns (A : Box X) : Nonempty (Columns A) := by
  obtain ⟨I,u,inj,m,c,b⟩ := exists_into_inj A
  choose J g cg ij h s using step (X:=X)
  let a : ℕ → Arr X := Nat.rec ⟨A,I,u,⟨_,c⟩,inj⟩ fun _ v =>
    ⟨v.tgt,J v,g v,⟨_,cg v⟩,ij v⟩
  refine ⟨⟨fun n => (a n).tgt, fun n => (a n).inj, ?_, u, fun n => g (a n),
    c, fun n => cg (a n), m, h (a 0), fun n => h (a (n+1))⟩⟩
  intro i t n
  induction n with
  | zero => rw [Nat.cast_zero,add_zero]; exact b t
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact s (a n) _ ih

namespace Columns

variable {A : Box X} (s : Columns A)

theorem loc : LocallyFinite s.I := by
  obtain ⟨i,b⟩ := A.exists_rawGE
  refine ⟨⟨i,fun n => (s.ge b n).mono (by omega)⟩,
    fun j => ⟨(j-i+1).toNat, fun n h => (s.ge b n).vanishes (by omega)⟩⟩

abbrev P : Box X := s.loc.box

def hproj : ∀ n, s.P.raw (s.I n)
  | 0 => 0
  | n+1 => (s.d n).comp (s.loc.proj n)

theorem closed_hproj (n) : (s.hproj n).Closed 1 := by
  cases n with
  | zero => exact .zero 1
  | succ n => exact (s.cd n).comp_right (s.loc.closed_proj n)

def hor : s.P.raw s.P :=
  s.loc.lift ⟨_, DG.joint_of_deg 1 (fun n => (s.closed_hproj n).deg)⟩

theorem closed_hor : s.hor.Closed 1 :=
  ⟨s.loc.lift.deg₀ ((DG.prodAll.deg_iff _).mpr fun n => (s.closed_hproj n).deg),
   s.loc.lift.cycle ((DG.prodAll.cycle_iff _).mpr fun n => (s.closed_hproj n).cyc)⟩

theorem hor_sq : s.hor.comp s.hor = 0 := by
  refine raw.ext' fun x a => DG.prodAll.ext ?_
  rintro (_|_|n)
  · rfl
  · exact map_zero (s.d 0 x)
  · exact (s.exact_d n x).apply_apply_eq_zero (s.loc.proj n x a)

def δ : s.P.raw s.P := s.P.differential + s.hor

theorem deg_δ : (s.P.raw s.P).Deg 1 s.δ :=
  (s.P.closed_differential.add s.closed_hor).deg

theorem δ_sq : s.δ.comp s.δ = 0 := by
  have h := s.closed_hor.cyc.eq
  rw [d_formula,s.closed_hor.deg.odd,tw_one] at h
  rw [δ,raw.add_comp,raw.comp_add,raw.comp_add,s.hor_sq,differential_sq,add_zero,zero_add]
  simpa using h

/-- Total complex. -/
@[instance_reducible] def total : Box X := s.P.setD s.δ s.deg_δ s.δ_sq

theorem inj_total : s.total.Inj :=
  ((s.loc.inj s.inj).of_retract _ _ s.P.to_ofGraded).of_retract _ _ s.total.of_toGraded

theorem ge_total {i} (a : A.RawGE i) : s.total.RawGE i :=
  s.loc.ge (fun n => (s.ge a n).mono (by omega))

variable {x : X.Pt}

def proj (n) : s.total.stalk x →+ (s.I n).stalk x :=
  (s.loc.proj n x).val

def inc (n) : (s.I n).stalk x →+ s.total.stalk x :=
  (s.loc.inc n x).val

theorem ext {u v : s.total.stalk x} (h : ∀ n, s.proj n u = s.proj n v) : u = v :=
  DG.prodAll.ext h

@[simp] theorem proj_inc (n) (a : (s.I n).stalk x) :
    s.proj n (s.inc n a) = a := s.loc.proj_inc ..

theorem proj_inc_ne {n m} (e : m ≠ n) (a : (s.I n).stalk x) :
    s.proj m (s.inc n a) = 0 := s.loc.proj_inc_ne e ..

theorem d_zero (b : s.total.stalk x) :
    s.proj 0 ((s.total.stalk x).d b) = ((s.I 0).stalk x).d (s.proj 0 b) :=
  add_zero _

theorem d_succ (n) (b : s.total.stalk x) :
    s.proj (n+1) ((s.total.stalk x).d b) =
      ((s.I (n+1)).stalk x).d (s.proj (n+1) b) + s.d n x (s.proj n b) :=
  rfl

def emb : A.raw s.total :=
  (s.total.ofGraded.comp s.P.toGraded).comp ((s.loc.inc 0).comp s.u)

theorem deg_emb : (A.raw s.total).Deg 0 s.emb :=
  raw.deg_comp (raw.deg_comp s.total.deg_ofGraded s.P.deg_toGraded)
    (raw.deg_comp (s.loc.closed_inc 0).deg s.cu.deg)

theorem emb_apply (a : A.stalk x) : s.emb x a = s.inc 0 (s.u x a) := rfl

@[simp] theorem proj_emb (a : A.stalk x) :
    s.proj 0 (s.emb x a) = s.u x a := s.proj_inc ..

@[simp] theorem proj_emb_succ (n) (a : A.stalk x) :
    s.proj (n+1) (s.emb x a) = 0 := s.proj_inc_ne (Nat.succ_ne_zero n) _

theorem monic_emb : s.emb.Monic :=
  fun x _ _ e => s.mono x (by simpa using congrArg (s.proj 0) e)

theorem d_emb (a : A.stalk x) :
    (s.total.stalk x).d (s.emb x a) = s.emb x ((A.stalk x).d a) := by
  apply s.ext
  rintro (_|_|n)
  · rw [s.d_zero,s.proj_emb,s.proj_emb]
    exact (s.cu.hom x).d_apply₀ a
  · simpa [s.d_succ] using (s.exact_u x).apply_apply_eq_zero a
  · simp [s.d_succ]

theorem closed_emb : s.emb.Closed 0 :=
  ⟨s.deg_emb,(raw.cycle_zero_iff s.deg_emb).mpr fun _ => s.d_emb⟩

/-- Chase in a stalk of the total complex. Given an element whose differential
is in `A`, kill its columns modulo boundaries from the right. The outermost
column is always in the kernel of the horizontal differential, so comes
from the previous column (at the last step, from `A`). -/
theorem chase (a : A.stalk x) (b : s.total.stalk x)
    (e : (s.total.stalk x).d b = s.emb x a) :
    ∃ c, (A.stalk x).d c = a ∧ (s.total.stalk x).Boundary (b - s.emb x c) := by
  obtain ⟨m,h⟩ : ∃ m, ∀ n, m < n → s.proj n b = 0 :=
    (s.loc.short b).imp fun _ h n mn => h n mn.le
  have top (m) (b : s.total.stalk x) (e : (s.total.stalk x).d b = s.emb x a)
      (h : ∀ n, m < n → s.proj n b = 0) : s.d m x (s.proj m b) = 0 := by
    simpa [s.d_succ,h _ (Nat.lt_succ_self _)] using congrArg (s.proj (m+1)) e
  induction m generalizing b with
  | zero =>
    obtain ⟨c,hc⟩ := (s.exact_u x _).mp (top 0 b e h)
    have hb : b = s.emb x c := by
      apply s.ext
      rintro (_|n)
      · rw [s.proj_emb,hc]
      · rw [s.proj_emb_succ,h _ (by omega)]
    subst b
    rw [s.d_emb] at e
    exact ⟨c,s.monic_emb x e,⟨0,by rw [map_zero,sub_self]⟩⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := (s.exact_d m x _).mp (top _ b e h)
    let y := (s.total.stalk x).d (s.inc m z)
    have h' : ∀ n, m < n → s.proj n (b-y) = 0 := by
      rintro (_|n) mn
      · omega
      dsimp only [y]
      rw [map_sub,s.d_succ,s.proj_inc_ne mn.ne',map_zero,zero_add]
      rcases (show m ≤ n by omega).eq_or_lt with rfl | lt
      · rw [s.proj_inc,hz,sub_self]
      rw [s.proj_inc_ne lt.ne',map_zero,sub_zero,h _ (by omega)]
    obtain ⟨c,f,w,g⟩ := ih (b-y) (by simp [y,e]) h'
    exact ⟨c,f,w+s.inc m z,by rw [map_add,g,sub_right_comm]; exact sub_add_cancel ..⟩

theorem qi_emb : s.emb.QI 0 := by
  refine ⟨s.closed_emb,fun x => ?_⟩
  rw [DG.Hom.qi_iff,DG.Hom.H_injective_iff,DG.Hom.H_surjective_iff]
  constructor
  · rintro a - ⟨b,e⟩
    obtain ⟨c,f,-⟩ := s.chase a b e
    exact ⟨c,f⟩
  · exact fun b h => s.chase 0 b (by rw [map_zero]; exact h)

end Columns

theorem exists_resolution (A : Box X) : Nonempty (Resolution A) := by
  obtain ⟨s⟩ := columns A
  exact ⟨⟨s.total,s.emb,s.inj_total,s.monic_emb,s.qi_emb,s.ge_total⟩⟩

end Backend

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
