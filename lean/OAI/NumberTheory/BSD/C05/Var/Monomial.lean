module

public import OAI.NumberTheory.BSD.C05.Var.Action
public import OAI.NumberTheory.BSD.C04.Wall.Bidiag
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Sub
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic

/-!
# Monomial row on terms

* `monpos`: exponent family for r-th monomial in two wall labels.
* `Bundle.monoRow` at arbitrary vertices; `Bundle.monoSlide` as Arrow.
* Length of `monoRow` image of PP cut when pencils are left exact on
  the cut (applied to arrow kernels). A PP existence corollary
  `PP.exists_mono`, realizing the length formula universally.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C05.Term

variable {ι κ : Bool → Type} {n : ℕ} {t : ℝ} {M : MarkAlg}

/-- Monomial wall label. -/
def monpos (w w' : DWall ι) (t : ℝ) (r : Fin (n+1)) : DWallPos ι :=
  (n - r.val) • w.single t + r.val • w'.single t

section

variable {w w' : DWall ι}

private theorem weight_nsmul (p : DWallPos ι) (n : ℕ) :
    (n • p).weight = n • p.weight := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, DWallPos.weight_add, ih]

private theorem pad_nsmul (p : DWallPos ι) (n : ℕ) (d : DInc ι κ) :
    (n • p).pad d = n • p.pad d := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, DWallPos.pad_add, ih]

theorem weight_monpos (h : w.Alt w') (ht : 0 ≤ t) (r : Fin (n+1)) :
    (monpos w w' t r).weight = ((n:ℝ)*t) • w.cost := by
  rw [monpos, DWallPos.weight_add, weight_nsmul, weight_nsmul, w.weight_single ht,
    w'.weight_single ht, ← h.cost, ← add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt), mul_smul,
    Nat.cast_smul_eq_nsmul]

theorem pad_monpos (w w' : DWall ι) (t : ℝ) (r : Fin (n+1)) (d : DInc ι κ) :
    (monpos w w' t r).pad d = monpos (w.pad d) (w'.pad d) t r := by
  rw [monpos, monpos, DWallPos.pad_add, pad_nsmul, pad_nsmul, DWall.pad_single, DWall.pad_single]

variable [∀ b, Finite (ι b)]

private theorem ofWalls_nsmul (p : DWallPos ι) (n : ℕ) :
    FLbl.ofWalls (M := M) (n • p) = FLbl.ofWalls p ^ n := by
  induction n <;> simp [*, succ_nsmul, pow_succ, FLbl.ofWalls_add]

theorem ofWalls_monpos (w w' : DWall ι) (t : ℝ) (r : Fin (n+1)) :
    FLbl.ofWalls (M := M) (monpos w w' t r) =
      FLbl.wall w t ^ (n-r.val) * FLbl.wall w' t ^ r.val := by
  rw [monpos, FLbl.ofWalls_add, ofWalls_nsmul, ofWalls_nsmul]
  rfl

theorem carry_monpos [∀ b, Finite (κ b)] (w w' : DWall ι) (t : ℝ)
    (r : Fin (n+1)) (d : DInc ι κ) :
    (monpos w w' t r).carry d = monpos (w.pad d) (w'.pad d) t r :=
  (DWallPos.carry_eq_pad ..).trans (pad_monpos ..)

theorem edge_monpos {x y : Vtx ι} (h : w.Alt w') (ht : 0 ≤ t)
    (hf : x.face ≤ y.face) (he : x.width + ((n:ℝ)*t) • w.cost = y.width)
    (r : Fin (n+1)) :
    Edge x (FLbl.ofWalls (M := M) (monpos w w' t r)) y :=
  ⟨hf, by rw [FLbl.deg_ofWalls, weight_monpos h ht, he]⟩

end

variable {C : Stage} [C.Tensor] {W : Ground M C} {s : Scope} {σ : Site}

namespace Bundle

variable (X : Bundle W)

def monoRow (σ : Site) (x y : Vtx σ.ax) (w w' : DWall σ.ax) (t : ℝ) (n : ℕ) :
    C.pi (fun _ : Fin (n+1) => X.obj ⟨σ,x⟩) ⟶ₒ X.obj ⟨σ,y⟩ :=
  ∑ r, X.act σ x y (.ofWalls (monpos w w' t r)) ∘ₒ Obj.eval _ r

theorem monoRow_apply (σ : Site) (x y : Vtx σ.ax) (w w' : DWall σ.ax)
    (t : ℝ) (n : ℕ) (p) :
    X.monoRow σ x y w w' t n p =
      ∑ r, X.act σ x y (.ofWalls (monpos w w' t r)) (p r) :=
  Hom.sum_apply ..

theorem monoRow_single (σ : Site) (x y : Vtx σ.ax) (w w' : DWall σ.ax)
    (t : ℝ) (r : Fin (n+1)) (p : X.obj ⟨σ,x⟩) :
    X.monoRow σ x y w w' t n (Obj.single _ r p) =
      X.act σ x y (.ofWalls (monpos w w' t r)) p := by
  rw [monoRow_apply, Finset.sum_eq_single r]
  · simp
  · intro i _ h; simp [h]
  · simp

def monoSlide (a b : Warp) (w w' : DWall (idx s)) (t : ℝ) (n : ℕ) :
    (Bundle.pi (fun _ : Fin (n+1) => X.pull a)).Map (X.pull b) :=
  ∑ r, (X.slide a b (monpos w w' t r)).comp (Bundle.eval _ r)

theorem monoSlide_via {d : DInc (idx s) σ.ax} (k : σ.Via s d) (a b : Warp)
    (w w' : DWall (idx s)) (t : ℝ) (n : ℕ) (x : Vtx σ.ax) :
    X.monoSlide a b w w' t n ⟨σ,x⟩ =
      X.monoRow σ (a σ x) (b σ x) (w.pad d) (w'.pad d) t n := by
  rw [monoSlide, Finset.sum_apply, monoRow]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Map.comp_apply, slide, k.walls, carry_monpos]
  rfl

end Bundle

variable {X : Bundle W} {U : X.Cut}

theorem Arrow.monoSlide (hX : X.Good s)
    {a b : Warp} {D E : DWidth (idx s)}
    (ha : a.Offset (vx ⊥ D)) (hb : b.Offset (vx ⊥ E))
    {w w' : DWall (idx s)} (h : w.Alt w') (ht : 0 ≤ t)
    (he : D + ((n:ℝ)*t) • w.cost = E) :
    Arrow s (X.monoSlide a b w w' t n) := by
  have A := hX.pull le_rfl ha (DFace.away_bot _)
  exact sum (.pi fun _ => A) (hX.pull le_rfl hb (DFace.away_bot _)) fun r _ =>
    (slide_width hX ha hb (by rw [weight_monpos h ht, he])).comp (eval (fun _ => A) r)

section

variable {w w' : DWall σ.ax} {x y : Vtx σ.ax}

theorem PP.monoRow (hu : PP s U) (h : w.Alt w') (ht : 0 ≤ t)
    (hx : σ.OK s x.face.val) (hy : σ.OK s y.face.val)
    (hf : x.face ≤ y.face) (he : x.width + ((n:ℝ)*t) • w.cost = y.width) :
    (X.monoRow σ x y w w' t n).map (Cut.pi (fun _ => U ⟨σ,x⟩)) ≤ U ⟨σ,y⟩ := by
  apply Hom.map_le.mpr
  intro p hp
  rw [X.monoRow_apply]
  exact (U ⟨σ,y⟩).sg.sum_mem (fun r _ =>
    hu.act_mem σ hx hy (edge_monpos h ht hf he r) (hp r))

end

end OAI.NumberTheory.BSD.C05.Term

namespace OAI.NumberTheory.BSD.C05.Rep

open Term

variable {ι : Bool → Type} [∀ b, Finite (ι b)] {M : MarkAlg}
variable {ok : DFace ι → Prop} {C : Stage}
variable (d : Diagram M ι ok C) (f : {f // ok f})
variable (w w' : DWall ι) (t : ℝ) {n : ℕ}

def monoRow (n : ℕ) (A B : DWidth ι) :
    C.pi (fun _ : Fin (n+1) => d.cell f A) ⟶ₒ d.cell f B :=
  GOp.monomials (d.op f (.wall w t)) (d.op f (.wall w' t)) n A B

theorem op_monom (r : Fin (n+1)) :
    GOp.monom (d.op f (.wall w t)) (d.op f (.wall w' t)) r =
      d.op f (.ofWalls (monpos w w' t r)) := by
  rw [ofWalls_monpos, GOp.monom, ← ops_apply, ← ops_apply, ← map_pow, ← map_pow,
    ← _root_.map_mul]
  rfl

theorem monoRow_apply (n : ℕ) (A B : DWidth ι) (p) :
    d.monoRow f w w' t n A B p =
      ∑ r, (d.op f (.ofWalls (monpos w w' t r))).run A B (p r) := by
  rw [monoRow, GOp.monomials_apply']
  simp_rw [op_monom]

variable {d}

theorem monoRow_natural {e : Diagram M ι ok C} (φ : d ⟶ᵣ e)
    (n : ℕ) (A B : DWidth ι) :
    φ.app ⟨f,B⟩ ∘ₒ d.monoRow f w w' t n A B =
      e.monoRow f w w' t n A B ∘ₒ Obj.Hom.piMap fun _ => φ.app ⟨f,A⟩ := by
  ext p
  rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, monoRow_apply, monoRow_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ => φ.naturality_op_apply ..

theorem len_monoRow_map (U : d.Cut) (n : ℕ) (A B : DWidth ι) :
    len ((d.monoRow f w w' t n A B).map (Obj.Cut.pi (fun _ => U.app ⟨f,A⟩))) =
      len (U.sub.monoRow f w w' t n A B).range := by
  rw [← Obj.Hom.len_map_of_injective (U.incl_injective ⟨f,B⟩), ← Obj.Hom.map_top,
    ← Obj.Hom.comp_map, monoRow_natural, Obj.Hom.comp_map, Obj.Hom.map_top,
    Obj.Cut.piMap_range, Cut.incl_app, Obj.Cut.range_incl]

variable {w w' t} {A B T : DWidth ι}

private theorem aligned (d : Diagram M ι ok C) (h : w.Alt w') (ht : 0 < t)
    (ha : A + t • w.cost = B) (hb : B + ((n:ℝ)*t) • w.cost = T) :
    A + (d.op f (.wall w t)).deg = B ∧
    A + (d.op f (.wall w' t)).deg = B ∧
    B + n • (d.op f (.wall w t)).deg = T := by
  rw [mul_smul, Nat.cast_smul_eq_nsmul] at hb
  rw [deg_op, deg_op, FLbl.deg_wall w ht.le, FLbl.deg_wall w' ht.le, ← h.cost]
  exact ⟨ha,ha,hb⟩

theorem Pencils.len_range_monoRow (hd : d.Pencils)
    (h : w.Alt w') (ht : 0 < t)
    (ha : A + t • w.cost = B) (hb : B + ((n:ℝ)*t) • w.cost = T) :
    len (d.monoRow f w w' t n B T).range =
      ((n:ℝ)+1) * (d.cell f B).vol - n * (d.cell f A).vol := by
  obtain ⟨h₁,h₂,h₃⟩ := aligned f d h ht ha hb
  exact (hd f (.wall h ht ht)).len_range_monomials h₁ h₂ h₃

theorem len_monoRow_cut (U : d.Cut) (hu : U.sub.Pencils)
    (h : w.Alt w') (ht : 0 < t)
    (ha : A + t • w.cost = B) (hb : B + ((n:ℝ)*t) • w.cost = T) :
    len ((d.monoRow f w w' t n B T).map (Obj.Cut.pi (fun _ => U.app ⟨f,B⟩))) =
      ((n:ℝ)+1) * len (U.app ⟨f,B⟩) - n * len (U.app ⟨f,A⟩) := by
  rw [len_monoRow_map, hu.len_range_monoRow f h ht ha hb,
    ← Obj.Cut.vol_sub, ← Obj.Cut.vol_sub]
  rfl

theorem Pencils.monoRow_injective [C.Strict] (hd : d.Pencils)
    (h : w.Alt w') (ht : 0 < t)
    (ha : A + t • w.cost = B) (hb : B + ((n:ℝ)*t) • w.cost = T)
    (hz : (n:ℝ) * (d.cell f A).vol = 0) :
    Function.Injective (d.monoRow f w w' t n B T) := by
  obtain ⟨h₁,h₂,h₃⟩ := aligned f d h ht ha hb
  apply Obj.Hom.ker_eq_bot.mp
  by_contra hne
  have H := HeckeWeil.AR.Strict.strictMono_len (bot_lt_iff_ne_bot.mpr hne)
  rw [Obj.Cut.len_bot, monoRow,
    (hd f (.wall h ht ht)).len_ker_monomials h₁ h₂ h₃, hz] at H
  exact (lt_irrefl _ H)

end OAI.NumberTheory.BSD.C05.Rep

namespace OAI.NumberTheory.BSD.C05.Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {s : Scope} {σ : Site}
variable {X : Bundle W} {U : X.Cut} {t : ℝ} {n : ℕ}

section

variable {w w' : DWall σ.ax} {f : DFace σ.ax} {A B T : DWidth σ.ax}

theorem Bundle.Good.monoRow_diag (hX : X.Good s) (hf : σ.OK s f)
    (h : w.Alt w') (ht : 0 ≤ t)
    (he : B + ((n:ℝ)*t) • w.cost = T) :
    X.monoRow σ (vx f B) (vx f T) w w' t n =
      (hX.diag σ).monoRow ⟨f,hf⟩ w w' t n B T := by
  ext p
  rw [monoRow_apply, Rep.monoRow_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Rep.op_run _ _ _ (by rw [FLbl.deg_ofWalls, weight_monpos h ht, he])]
  rfl

theorem PP.len_monoRow (hu : PP s U) (hp : (hu.diag σ).sub.Pencils) (hf : σ.OK s f)
    (h : w.Alt w') (ht : 0 < t)
    (ha : A + t • w.cost = B) (hb : B + ((n:ℝ)*t) • w.cost = T) :
    len ((X.monoRow σ (vx f B) (vx f T) w w' t n).map
      (Cut.pi (fun _ => U ⟨σ,vx f B⟩))) =
      ((n:ℝ)+1) * len (U ⟨σ,vx f B⟩) - n * len (U ⟨σ,vx f A⟩) := by
  rw [hu.good.monoRow_diag hf h ht.le hb]
  exact Rep.len_monoRow_cut ⟨f,hf⟩ (hu.diag σ) hp h ht ha hb

end

/-- PP cut given by image on a monomial row; its length formula. -/
theorem PP.exists_mono (hu : PP s U) (hp : ∀ σ, (hu.diag σ).sub.Pencils)
    (w : DWall (idx s)) (ht : 0 < t) (n : ℕ) :
    ∃ V : X.Cut, PP s V ∧ V ≤ U ∧ ∀ z : World, z.Valid s →
      len (V z) =
        ((n:ℝ)+1) * len (U ((shiftWidth ((-((n:ℝ)*t)) • w.cost)).world z)) -
        n * len (U ((shiftWidth ((-(((n:ℝ)+1)*t)) • w.cost)).world z)) := by
  let A := (-(((n:ℝ)+1)*t)) • w.cost
  let B := (-((n:ℝ)*t)) • w.cost
  have he : B + ((n:ℝ)*t) • w.cost = 0 := by unfold B; rw [neg_smul, neg_add_cancel]
  have he' : A + t • w.cost = B := by
    unfold A B; rw [← add_smul, add_mul, one_mul, neg_add, add_assoc, neg_add_cancel, add_zero]
  obtain ⟨w',h⟩ := w.exists_alt
  have hd := Arrow.monoSlide hu.good (offset_shiftWidth B) offset_id h ht.le he
  have hv := (pi (fun _ => hu.pullWidth B)).map hd
  refine ⟨_, hv.inf hu, inf_le_right, ?_⟩
  rintro ⟨τ,x⟩ (hx : τ.OK s x.face.val)
  let d := hx.on.inc
  have pad (R : DWidth (idx s)) : τ.width R = R.pad d :=
    (hx.on.width R).trans (DWidth.carry_eq_pad ..)
  have ha : x.width + τ.width A + t • (w.pad d).cost = x.width + τ.width B := by
    rw [add_assoc, DWall.cost_pad, pad, pad, ← DWidth.pad_smul, ← DWidth.pad_add, he']
  have hb : x.width + τ.width B + ((n:ℝ)*t) • (w.pad d).cost = x.width := by
    rw [add_assoc, DWall.cost_pad, pad, ← DWidth.pad_smul, ← DWidth.pad_add, he,
      DWidth.pad_zero, add_zero]
  rw [Pi.inf_apply, Bundle.Map.map_apply, X.monoSlide_via hx.on.via]
  have le := hu.monoRow (x := shiftWidth B τ x) (y := x) (h.pad d) ht.le hx hx le_rfl hb
  refine (congrArg len (inf_eq_left.mpr le)).trans ?_
  exact hu.len_monoRow (hp τ) hx (h.pad d) ht ha hb

end OAI.NumberTheory.BSD.C05.Term
