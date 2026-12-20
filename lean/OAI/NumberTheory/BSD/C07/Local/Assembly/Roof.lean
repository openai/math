module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Veil
public import OAI.NumberTheory.BSD.C07.Local.Cube.Crate

/-!
# The horizontal roof and the loft

Use the common Twin for the ambient horizontal axis pair.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

variable {g : Grid E}

theorem Grid.pair_w {i j} (ne : i ≠ j) (e : g.J = {i,j}) (a : Addr) :
    g.w a = i.w (a i - g.o i) + j.w (a j - g.o j) := by
  rcases g with ⟨o,J,d⟩
  change J = _ at e; subst J
  exact diagW_pair ne _

theorem pair_window {i j} (ne : i ≠ j) (e : g.J = {i,j})
    {f : Addr → ℚ} (h : ∀ {a}, g.Live a → f a - f g.o = a j - g.o j) :
    Window g {i,j} (fun a => i.w (a i) + j.w (f a)) :=
  ⟨e.subset, fun ha => by
    rw [Grid.pair_w ne e, ← h ha, Axis.w_sub, Axis.w_sub,
      sub_add_sub_comm, sub_add_cancel]
  ⟩

def cube (E : Geo) (q : ℚ) : Grid E :=
  ⟨fun _ => q, {ay,ax,az}, by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> rfl⟩

theorem cube_lo (E : Geo) (q) : ({ay,ax} : Scope) ⊆ (cube E q).J := by simp [cube]
theorem cube_hi (E : Geo) (q) : ({ay,az} : Scope) ⊆ (cube E q).J := by simp [cube]

def horizWidth (a : Addr) := Frob.diagW ax az (a ax) (a az)

namespace Beacon

variable (b : Beacon S E p ω)

@[implicit_reducible] def roof : Sheet b.pt.D where
  obj a := b.twin.Z.eval (horizWidth a)
  op i a c s :=
    if i = ay then slide b.twin.Z.eval (horizWidth a) (horizWidth c)
    else b.twin.Z.act _ _ s

theorem roof_y (a c s) :
    b.roof.op ay a c s = slide b.twin.Z.eval (horizWidth a) (horizWidth c) :=
  ite_eq_left rfl

theorem roof_off {i : Axis} (hi : i ≠ ay) (a c s) :
    b.roof.op i a c s = b.twin.Z.act (horizWidth a) (horizWidth c) s :=
  ite_eq_right hi

private def isoRoof (e : g.J = {ax,az}) :
    IsoOn g b.roof (eval b.twin.Z horizWidth) where
  iso _ := .refl _
  sq {i _ _ _} m := by
    have hi := m.mem
    have ne : i ≠ ay := by rintro rfl; simp [e, y_ne_z] at hi
    rw [b.roof_off ne]
    exact .vid _

variable [Probes.PointAPI]
variable {P : Probes E S.A.N} (hp : P.Good S.k.N)

@[implicit_reducible]
def gauge (hp : P.Good S.k.N) : Gauge E b.pt.D :=
  ⟨b.pt.pushKLin S.k, P.point b.pt, hp.point b.pt⟩

def H (P : Probes E S.A.N) (q : ℚ) : QPair :=
  (P.point b.pt).H b.twin.Z (Frob.diagW ax az q q)

variable [Probes.API] {q : ℚ}

include hp

theorem H_pos (hq : 0 < q) : (b.H P q).Pos :=
  (hp.point b.pt).api.H_pos b.twin.linear (b.twin.good hq hq)

theorem mixed [EP.EulerAPI] (hq : 0 < q) :
    Mixed ax az p.val.val (b.c P) (b.H P q) :=
  b.twin.mixed (hp.point b.pt).api rfl rfl hq hq

variable [ChorusAPI] [MarkAPI] [Probes.ShortAPI]
    [AG.stage.GradeAPI] [AG.EncodeAPI] [Probes.SubstAPI]

theorem hc (hq : 0 < q) :
    (cube E q).On {ax,az} (fun t => b.roof.HC (b.gauge hp) t (b.H P q)) := by
  constructor
  · simp [cube]
  intro t sl e
  have eq : horizWidth t.o = Frob.diagW ax az q q := by
    rw [horizWidth, sl.here (i := ax) (by simp [e]), sl.here (i := az) (by simp [e])]
    rfl
  have win : Window t {ax,az} horizWidth :=
    pair_window x_ne_z e (f := (· az)) (fun _ => rfl)
  have good : b.twin.Z.Good (horizWidth t.o) := eq.symm ▸ b.twin.good hq hq
  have := (hc_eval (d := b.gauge hp) win b.twin.linear good).iso (b.isoRoof e).symm
  rw [eq] at this
  exact this

variable [RFClosed] [SlotAPI]
variable {κ : Type} [Finite κ] {D : Kit S E ⊤ κ} {K : ℝ} (v : Veil κ)

theorem loft (h : Ready D K P) (hq : 0 < q) :
    Loft ay ax az (v.lower b D) (v.upper b D) b.roof (b.gauge hp) (cube E q) (b.H P q) := by
  have sh := v.shine b h (g := cube E q) hq
  exact ⟨rfl,y_ne_x,y_ne_z,sh.1,sh.2,fun ha => v.commute b h (hq.trans_le (ha.le _)),
    b.hc hp hq⟩

omit hp in
abbrev room (b : Beacon S E p ω) (D : Kit S E ⊤ κ) (v : Veil κ) :=
  hall ay (v.pole b D) b.roof

theorem matches_of_crates [EP.EulerAPI] (h : Ready D K P) (hq : 0 < q)
    {ι : Type} [Fintype ι] [Nonempty ι] (U : ι → (b.room D v).Part)
    (u : ∀ i, Crate ay ax az (v.lower b D) (v.upper b D) b.roof (b.gauge hp) (cube E q) (U i))
    (detect : ∀ {a}, (cube E q).Live a → a ay = q →
      ∀ r : (b.room D v).obj a, (∀ i, r ∈ U i a) → r = 0) :
    Matches (v.lower b D q) (v.upper b D q) (b.c P) p.val.val :=
  (b.loft hp v h hq).rotate (b.H_pos hp hq) (b.mixed hp hq) u detect

end Beacon
end OAI.NumberTheory.BSD.C07.Local
