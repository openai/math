module

public import OAI.ArithmeticGeometry.FunctionField.LineBundles
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic

/-!
# Picard dictionary from atlas to discontinuously framed lines
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.ArithmeticGeometry.FunctionField
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison

variable {X Y : Scheme.{0}}

def germU {U : X.Opens} (s : Γ(X, U)ˣ) (x : X) (h : x ∈ U) : (X.Os x)ˣ :=
  Units.map (X.germOs U x h).toMonoidHom s

def ev (x : X) : X.Rawˣ →* (X.Os x)ˣ :=
  Units.map (Pi.evalMonoidHom _ x)

structure Triv (a : Atlas X) (L : X.Line) where
  u : X → X.Rawˣ
  reg (i : X) : L.RegOn (a.U i) (u i).val
  eqn (i j x : X) (hi : x ∈ a.U i) (hj : x ∈ a.U j) :
    germU (a.g i j) x ⟨hi, hj⟩ = ev x (u j) / ev x (u i)

private def evs (f : ∀ x : X, (X.Os x)ˣ) : X.Rawˣ where
  val x := f x
  inv x := ↑(f x)⁻¹
  val_inv := funext fun x => (f x).val_inv
  inv_val := funext fun x => (f x).inv_val

private lemma ev_evs (f : ∀ x : X, (X.Os x)ˣ) (x : X) :
    ev x (evs f) = f x := rfl

theorem exists_triv (a : Line X) : ∃ L, Nonempty (Triv a.toAtlas L) := by
  classical
  let u (i : X) := evs fun x =>
    if h : x ∈ a.U i then germU (a.g x i) x ⟨a.mem _, h⟩ else 1
  have e (i j x : X) (hi : x ∈ a.U i) (hj : x ∈ a.U j) :
      germU (a.g i j) x ⟨hi, hj⟩ = ev x (u j) / ev x (u i) := by
    simp only [u, ev_evs, dite_eq_left hi, dite_eq_left hj]
    rw [eq_div_iff_mul_eq', mul_comm]
    exact a.cocycle x i j x (a.mem _) hi hj
  let b : LineBundle.Atlas X.𝒪 := {
    Frame := fun x v => ∃ i, x ∈ a.U i ∧ v = u i
    cover := fun x => ⟨_, x, a.mem x, rfl⟩
    eventually := by
      rintro x _ ⟨i, h, rfl⟩
      exact Filter.mem_of_superset ((a.U i).isOpen.mem_nhds h) fun _ hy => ⟨i, hy, rfl⟩
    compat := by
      rintro x _ _ ⟨i, h, rfl⟩ ⟨j, h', rfl⟩
      apply Scheme.RegAt.to𝒪
      refine ⟨a.U i ⊓ a.U j, ⟨h, h'⟩, (a.g i j).val, ?_⟩
      intro y hy
      have r := e i j y hy.1 hy.2
      rw [div_eq_mul_inv, mul_comm] at r
      exact congrArg Units.val r.symm
  }
  exact ⟨_, ⟨⟨u, fun i _ hx => b.regAt_line ⟨i, hx, rfl⟩, e⟩⟩⟩

namespace Triv

variable {a : Atlas X} {L : X.Line}

private theorem ratio_section {U : X.Opens} {u v : X.Rawˣ}
    (hu : L.RegOn U u.val) (hv : L.RegOn U v.val) :
    ∃ s : Γ(X, U)ˣ, ∀ x hx, germU s x hx = ev x v / ev x u := by
  have h : X.RegOn U (u⁻¹ * v : X.Rawˣ).val := hu.frame_iff'.mp hv
  obtain ⟨s, hs⟩ := h.exists_section
  obtain ⟨t, ht⟩ := h.units_inv.exists_section
  have he : s * t = 1 := by
    apply X.germOs_ext
    intro x hx
    rw [map_mul, hs, ht, map_one]
    exact (ev x (u⁻¹ * v)).val_inv
  refine ⟨⟨s, t, he, (mul_comm ..).trans he⟩, fun x hx => ?_⟩
  rw [div_eq_mul_inv, mul_comm (ev x v)]
  exact Units.ext (hs x hx)

theorem zero_iff (t : Triv a L) : X.pic L = 0 ↔ Coboundary a := by
  change _ ↔ ∃ s : ∀ i, Γ(X, a.U i)ˣ,
    ∀ i j x (hi : x ∈ a.U i) (hj : x ∈ a.U j),
      germU (a.g i j) x ⟨hi,hj⟩ = germU (s j) x hj / germU (s i) x hi
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (X.pic_eq_zero.mp h).symm
    rw [mul_one] at hu
    subst L
    choose s hs using fun i => ratio_section ((X.reg_principalLine u).regOn _) (t.reg i)
    refine ⟨s, fun i j x hi hj => ?_⟩
    rw [hs, hs, t.eqn i j x hi hj, div_div_div_cancel_right]
  · rintro ⟨s, hs⟩
    let u := evs fun x => ev x (t.u x) / germU (s x) x (a.mem x)
    suffices h : L.Reg u.val by rw [h.eq_principalLine, X.pic_principalLine]
    intro i
    apply (t.reg i (a.mem i)).frame_iff'.mpr
    refine ⟨_, a.mem i, ((s i)⁻¹).val, fun x hx => ?_⟩
    have eq : (ev x (t.u i))⁻¹ * ev x u = (germU (s i) x hx)⁻¹ := by
      rw [ev_evs, mul_div_assoc', mul_comm, ← div_eq_mul_inv,
        ← t.eqn i x x hx (a.mem x), hs i x x hx (a.mem x), div_right_comm,
        div_self', one_div]
    rw [show (germU (s i) x hx)⁻¹ = germU (s i)⁻¹ x hx from rfl] at eq
    exact congrArg Units.val eq

private theorem lift (t : Triv a L) : ∃ l : Line X, l.toAtlas = a := by
  refine ⟨⟨a, fun i j k x hi hj hk => ?_⟩, rfl⟩
  suffices germU (a.g i j) x ⟨hi,hj⟩ * germU (a.g j k) x ⟨hj,hk⟩ =
    germU (a.g i k) x ⟨hi,hk⟩ from this
  rw [t.eqn i j x hi hj, t.eqn j k x hj hk, t.eqn i k x hi hk, mul_comm, div_mul_div_cancel]

private theorem frame (L : X.Line) (x : X) :
    ∃ (U : X.Opens) (u : X.Rawˣ), x ∈ U ∧ L.RegOn U u.val := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨U, hx, h⟩ := hu.exists_regOn
  exact ⟨U, u, hx, h⟩

private theorem exists_line (L : X.Line) : ∃ l : Line X, Nonempty (Triv l.toAtlas L) := by
  choose U u mem reg using frame L
  choose g hg using fun i j => ratio_section (U := U i ⊓ U j)
    ((reg i).mono fun _ h => h.1) ((reg j).mono fun _ h => h.2)
  let t : Triv ⟨U, mem, g⟩ L := ⟨u, reg, fun i j x _ _ => hg i j x _⟩
  obtain ⟨l, hl⟩ := t.lift
  exact ⟨l, hl.symm ▸ ⟨t⟩⟩

private lemma germU_restrict {U V : X.Opens} (s : Γ(X, U)ˣ) (i : V ≤ U) (x : X) (hx : x ∈ V) :
    germU (restrictUnit s i) x hx = germU s x (i hx) :=
  Units.ext (X.germOs_res (homOfLE i) x hx s.val)

private lemma germU_div {U : X.Opens} (s t : Γ(X, U)ˣ) (x : X) (hx : x ∈ U) :
    germU (s / t) x hx = germU s x hx / germU t x hx :=
  map_div (Units.map (X.germOs U x hx).toMonoidHom) ..

variable {l m : Line X} {M : X.Line}

private def quot (t : Triv l.toAtlas L) (v : Triv m.toAtlas M) :
    Triv (ratio l m) (L / M) where
  u i := t.u i / v.u i
  reg i _ h := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (t.reg i h.1).mul (v.reg i h.2).inv
  eqn i j x hi hj := by
    change x ∈ l.U i ⊓ m.U i at hi
    change x ∈ l.U j ⊓ m.U j at hj
    have hx : x ∈ (l.U i ⊓ m.U i) ⊓ (l.U j ⊓ m.U j) := ⟨hi, hj⟩
    change germU
      (restrictUnit (l.g i j) (inf_le_inf inf_le_left inf_le_left) /
       restrictUnit (m.g i j) (inf_le_inf inf_le_right inf_le_right)) x hx = _
    rw [germU_div, germU_restrict, germU_restrict, t.eqn i j x hi.1 hj.1,
      v.eqn i j x hi.2 hj.2, map_div, map_div, div_div_div_comm]

private theorem iso (t : Triv l.toAtlas L) (v : Triv m.toAtlas M) :
    X.pic L = X.pic M ↔ Coboundary (ratio l m) := by
  rw [← sub_eq_zero, ← X.pic_div]
  exact (t.quot v).zero_iff

private def pull {m' : Line Y} {M' : Y.Line} (t : Triv m'.toAtlas M') (f : X ⟶ Y) :
    Triv (inverseImage f m') (f.lineMap M') where
  u i := Units.map f.rawMap.toMonoidHom (t.u (f i))
  reg i := (t.reg (f i)).pull f
  eqn i j x hi hj := by
    let φ := Units.map (f.mapOs x).toMonoidHom
    have h : φ (germU (m'.g (f i) (f j)) (f x) ⟨hi,hj⟩) =
        germU ((inverseImage f m').g i j) x ⟨hi,hj⟩ :=
      Units.ext (f.mapOs_germOs (m'.U (f i) ⊓ m'.U (f j)) x ⟨hi,hj⟩ (m'.g (f i) (f j)).val)
    rw [← h, t.eqn (f i) (f j) (f x) hi hj, map_div]
    rfl

end Triv

def framed (l : Line X) : X.Line := (exists_triv l).choose
def framing (l : Line X) : Triv l.toAtlas (framed l) :=
  (exists_triv l).choose_spec.some

private theorem Triv.cl {l : Line X} {L : X.Line} (t : Triv l.toAtlas L) :
    X.pic (framed l) = X.pic L :=
  ((framing l).iso t).mpr ((t.iso t).mp rfl)

private theorem Triv.cl_lift {a : Atlas X} {L : X.Line} (t : Triv a L) :
    ∃ l : Line X, l.toAtlas = a ∧ X.pic (framed l) = X.pic L := by
  obtain ⟨l, rfl⟩ := t.lift
  exact ⟨l, rfl, t.cl⟩

theorem framed_surjective : Function.Surjective fun l => X.pic (framed l) := by
  intro c
  obtain ⟨L, rfl⟩ := X.pic_surjective c
  obtain ⟨l, ⟨t⟩⟩ := Triv.exists_line L
  exact ⟨l, t.cl⟩

theorem framed_iso (l m : Line X) :
    X.pic (framed l) = X.pic (framed m) ↔ Coboundary (ratio l m) :=
  (framing l).iso (framing m)

theorem framed_sub (l m : Line X) :
    ∃ n : Line X, n.toAtlas = ratio l m ∧
      X.pic (framed n) = X.pic (framed l) - X.pic (framed m) :=
  ((framing l).quot (framing m)).cl_lift

theorem framed_pull (f : X ⟶ Y) (m : Line Y) :
    ∃ l : Line X, l.toAtlas = inverseImage f m ∧
      f.picMap (Y.pic (framed m)) = X.pic (framed l) := by
  obtain ⟨l, h, h'⟩ := ((framing m).pull f).cl_lift
  exact ⟨l, h, h'.symm⟩

/-- Picard groups for the statement. -/
abbrev picard : Picard where
  Pic X := X.Pic
  pull f := f.picMap
  cl l := Scheme.pic _ (framed l)
  surj := framed_surjective
  iso := framed_iso
  sub := framed_sub
  pull_cl := framed_pull

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
