module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cowl
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tech
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMatch

/-!
# Taut operators from matrices of light

Spokes on guarded caps turn them into explicit matrix operators. We use
`glide` notation of Tech for the latter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ENV Function Local Studio Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D}
  {p : ℕ} [Fact p.Prime]
  {I J : Type} [Fintype I] [Fintype J]
  {S : List (ℝ →+o D)} {K L : Set D}

namespace Studio.Fabric

omit [IsOrderedAddMonoid D] in
theorem CapGuard.capSeen (h : F.CapGuard e S K) (d) : F.CapSeen e S K d :=
  fun u hu => (F.seen_iff e).mpr <| (h u hu).imp fun _ ⟨ha,j⟩ => ⟨ha,j.to d⟩

namespace Spokes

variable (s : F.Spokes G I)

def capCol (S K d) :=
  LinearMap.pi fun i => (s.capPr S K d i).f

theorem capCol_bij (S K d) : Bijective (s.capCol S K d) := s.cap_bij S K d

theorem capCol_eval (S K d u) (hu : 0 ≤ u) (z) :
    across (F.capEval S K d u hu) (s.capCol S K d z) =
      ((s.slot _ d).f ((G.capEval S K d u hu).f z) : I → F.slot _ d) :=
  funext fun i => s.capPr_eval _ _ _ i u hu z

theorem capCol_up {d d' : D} (S K) (h : d ≤ d') (z) :
    s.capCol S K d' ((G.capUp S K h).f z) =
      across (F.capUp S K h) (s.capCol S K d z) :=
  funext fun i => s.capPr_up _ _ h i z

end Spokes
end Studio.Fabric

namespace Local.Lit

variable (l : Lit p F e) (s : F.Spokes G I) (t : F.Spokes H J)
  (M : Matrix I J (Light p))

def lamp (h : F.AllSeen e K) : H.Op G K 0 :=
  s.block t (M.map (l.operator h))

theorem lamp_restrict (h : F.AllSeen e K) (k : F.Covers K L) :
    (l.lamp s t M h).restrict (s.covers k) = l.lamp s t M (h.through k) := by
  rw [lamp, lamp, s.block_restrict _ _ k (t.covers k)]
  apply congrArg
  exact Matrix.ext fun _ _ => l.operator_restrict ..

theorem slot_lamp (h : F.AllSeen e K) (d z) :
    ((s.slot K d).f (((l.lamp s t M h).diag d).f z) : I → F.slot K d) =
      glide (l.act (h d)) M ((t.slot K d).f z) := by
  funext i
  rw [Op.diag, s.slot_map t, lamp, s.entry_block]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.map_apply, ← Op.diag, operator_diag]; rfl

def lantern : H.Taut G e where
  op _ ha := l.lamp s t M (fun _ => F.seen_win e ha)
  short ha k := l.lamp_restrict _ _ _ _ (F.short_cover e ha k)

omit [Fintype I] in
private theorem eq_col {d} {x y : I → F.cap S K d}
    (h : ∀ u (hu : 0 ≤ u),
      across (F.capEval S K d u hu) x = across (F.capEval S K d u hu) y) :
    x = y :=
  funext fun i => F.cap_ext _ _ _ (fun u hu => congrFun (h u hu) i)

theorem lantern_extend (g : F.CapGuard e S K) (d z) :
    s.capCol S K d (((l.lantern s t M).extend (s.capGuard g) d).f z) =
      glide (l.capAct (g.capSeen d)) M (t.capCol S K d z) := by
  apply eq_col
  intro u hu
  obtain ⟨a,ha,i⟩ := g u hu
  have w (r) : (l.act (g.capSeen d u hu) r).comp (F.capEval S K d u hu) =
      (F.capEval S K d u hu).comp (l.capAct (g.capSeen d) r) :=
    (Hom.ext_apply (l.capAct_eval _ _ hu r)).symm
  rw [← glide_across _ _ _ w, s.capCol_eval, t.capCol_eval,
    Taut.eval_extend _ _ _ hu ha (s.covers i)]
  simp only [lantern]
  erw [l.lamp_restrict _ _ _ _ i]
  exact l.slot_lamp ..

theorem lantern_cap (K d z) :
    s.capCol [e] K d (((l.lantern s t M).cap K d).f z) =
      glide (l.capOne K d) M (t.capCol [e] K d z) :=
  l.lantern_extend _ _ _ (F.capGuard_one e K) ..

end Local.Lit

variable {X Y Z : Warp R D}

namespace Studio.Warp

namespace Flat

variable (h : X.Flat p)
include h

omit [Fact p.Prime] [IsOrderedAddMonoid D] in
theorem kill_slot (m) (K d) (z : (X.F m).slot K d) :
    p ^ m • z = 0 := by
  obtain ⟨z,rfl⟩ := (X.F m).rf_surj K d z
  rw [← map_nsmul]
  have : p ^ m • z = 0 := (h d).killed m z
  rw [this, map_zero]

omit [Fact p.Prime] in
theorem kill_cap (m) (S K d) (z : (X.F m).cap S K d) :
    p ^ m • z = 0 := by
  ext u hu
  rw [map_nsmul, map_zero]
  exact h.kill_slot ..

omit h [Fact p.Prime] in
private theorem act_kill {W : DC R} {m : ℕ}
    {A : Type*} [Ring A] (φ : A →+* End W) (k : ∀ z : W, p ^ m • z = 0) :
    φ ((p : A) ^ m) = 0 := by
  rw [← Nat.cast_pow, map_natCast, ← nsmul_one]
  ext z
  rw [Hom.nsmul_f, LinearMap.smul_apply, k]
  rfl

variable {A : Type*} [Ring A]

omit [Fact p.Prime] [IsOrderedAddMonoid D] in
theorem slot_kills {m d} (φ : A →+* End ((X.F m).slot K d)) :
    φ ((p : A)^m) = 0 :=
  act_kill φ (h.kill_slot _ _ _)

omit [Fact p.Prime] in
theorem cap_kills {m d} (φ : A →+* End ((X.F m).cap S K d)) :
    φ ((p : A)^m) = 0 :=
  act_kill φ (h.kill_cap _ _ _ _)

end Flat

namespace Spokes

variable (s : X.Spokes Y I)

theorem slot_down (K d) {m n} (h : m ≤ n) (z) :
    ((((s.sp m).slot K d).f (((Y.slot K d).down h).f z)) : I → (X.F m).slot K d) =
      across ((X.slot K d).down h) (((s.sp n).slot K d).f z) :=
  funext fun i => s.pr_down K d h i z

theorem capCol_down (S K d) {m n} (h : m ≤ n) (z) :
    (s.sp m).capCol S K d (((Y.cap S K d).down h).f z) =
      across ((X.cap S K d).down h) ((s.sp n).capCol S K d z) :=
  funext fun i => s.capPr_down S K d h i z

end Spokes
end Studio.Warp

namespace Local.Gleam

variable {ι : Type*} {b : ι → Pin →+o D}
    (g : Gleam p X b) (x : ι)
    (s : X.Spokes Y I) (t : X.Spokes Z J)
    (M : ℕ → Matrix I J (Light p))

def lantern : Z.Roll Y (timer p (b x)) :=
  fun m => (g.lit m x).lantern (s.sp m) (t.sp m) (M m)

theorem lantern_OK (f : X.Flat p)
    (c : ∀ {m n}, m ≤ n → BKF.CongMat ((p : Light p)^m) (M n) (M m)) :
    (g.lantern x s t M).OK := by
  intro m n h a ha d z
  let e := timer p (b x)
  let L : Set D := {e a}
  have i (m) : (X.F m).AllSeen e L := fun _ => (X.F m).seen_win e ha
  let w m := (g.lit m x).lamp (s.sp m) (t.sp m) (M m) (i m)
  change ((Y.slot L d).down h).f (((w n).diag d).f z) =
    ((w m).diag d).f (((Z.slot L d).down h).f z)
  apply ((s.sp m).slot_bij L d).1
  change (_ : I → (X.F m).slot L d) = _
  have down (r) :
      ((g.lit m x).act (i m d) r).comp ((X.slot L d).down h) =
        ((X.slot L d).down h).comp ((g.lit n x).act (i n d) r) :=
    (Hom.ext_apply (g.down h x _ _ r)).symm
  dsimp only [w]
  rw [s.slot_down, Lit.slot_lamp, Lit.slot_lamp, t.slot_down,
    ← glide_across _ _ _ down]
  exact glide_congr _ (c h) (f.slot_kills _) _

end Local.Gleam
end OAI.NumberTheory.Langlands.BlochKato.TP
