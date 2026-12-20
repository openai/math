module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fraction
public import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Local

/-!
# Fraction API for cylinder calculations

On a positive interval, call a back object **live** if reduction of
a positive rank bundle; call a cut **strong** if cut-specialization
from such bundle. We need

* normalization of fractional length;
* adjoining cylinders (lattice map, preserves length);
* strong scaling of lengths of arbitrary cuts in a separate factor;
* spectator stability for strong packet fans.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR
attribute [local instance] Coh.blFrac

structure Positive {W : Coh} (A : W.C.Ob) : Prop where
  bundle : W.Bundle A
  pos : 0 < W.r A

structure Live {W : Coh} (v : W.Place) (h : ℝ) (A : W.C.Back.Ob) : Prop where
  normal : v.Normal
  pos : 0 < h
  up : ∃ B : W.C.Ob, Positive B ∧ v.bred h B = A

structure Strong {W : Coh} (v : W.Place) (h : ℝ) (A : W.C.Back.Ob)
    (U : W.C.Back.Cut) : Prop extends Live v h A where
  lift : ∃ B X, Positive B ∧ X ≤ (W.H B).full ∧ v.bred h B = A ∧ v.bar h B X = U

variable {W : Coh} {v : W.Place} {h : ℝ} {A B : W.C.Back.Ob}
  {U U' V V' : W.C.Back.Cut} {C D : W.C.Ob}

theorem Positive.bred (a : Positive C) (n : v.Normal) (hh : 0 < h) :
    Live v h (v.bred h C) := ⟨n, hh, C, a, rfl⟩

theorem Positive.bar (a : Positive C) (n : v.Normal) (hh : 0 < h) {X}
    (x : X ≤ (W.H C).full) : Strong v h (v.bred h C) (v.bar h C X) :=
  ⟨a.bred n hh, C, X, a, x, rfl, rfl⟩

theorem Positive.mul (a : Positive C) (b : Positive D) :
    Positive (C*D) :=
  ⟨a.bundle.mul b.bundle, W.r_mul C D ▸ mul_pos a.pos b.pos⟩

theorem Strong.le [BackAPI] (u : Strong v h A U) : U ≤ A.full := by
  obtain ⟨_, _, _, _, rfl, rfl⟩ := u.lift
  exact v.bar_le ..

variable [BackLocal] [W.Strict]

namespace Live

variable (a : Live v h A)
include a

theorem mul (b : Live v h B) : Live v h (A*B) := by
  obtain ⟨_, c, rfl⟩ := a.up
  obtain ⟨_, d, rfl⟩ := b.up
  rw [← v.bred_mul a.pos.le]
  exact (c.mul d).bred a.normal a.pos

theorem bmass_pos : 0 < W.bmass A.full := by
  obtain ⟨_, c, rfl⟩ := a.up
  rw [a.normal.bmass_bred a.pos.le c.bundle]
  exact mul_pos a.pos c.pos

theorem strict : IsStrictOn ⊥ A.full W.bmass := by
  obtain ⟨_, _, rfl⟩ := a.up
  exact v.strictOn_bred a.pos.le _

theorem len_eq (u : U ≤ A.full) : len U = W.bmass U / W.bmass A.full := by
  apply W.blFrac_eq u
  simpa using a.strict.strict.monotoneOn

theorem len_full : len A.full = 1 := by
  rw [a.len_eq le_rfl, div_self a.bmass_pos.ne']

theorem strict_len : IsStrictOn ⊥ A.full len := by
  refine ⟨.ofLen bot_le, ?_⟩
  intro X hx Y hy hxy
  rw [a.len_eq hx.2, a.len_eq hy.2]
  exact (div_lt_div_iff_of_pos_right a.bmass_pos).mpr (a.strict.strict hx hy hxy)

omit [BackLocal] [W.Strict] in
theorem full [BackAPI] : Strong v h A A.full := by
  obtain ⟨_, c, rfl⟩ := a.up
  simpa only [v.bar_full a.pos.le c.bundle] using c.bar a.normal a.pos le_rfl

end Live

variable [BackAPI]

theorem Positive.len_bar (a : Positive C) (n : v.Normal) (hh : 0 < h) {X}
    (x : X ≤ (W.H C).full) : len (v.bar h C X) = len X / W.r C := by
  rw [(a.bred n hh).len_eq (v.bar_le ..), n.bmass_bred hh.le a.bundle,
    n.bmass_bar hh.le ⟨a.bundle, x⟩, mul_div_mul_left _ _ hh.ne']

theorem Strong.rmul (u : Strong v h A U) (hy : Strong v h B V) :
    Strong v h (A*B) (U ⊛ V) := by
  obtain ⟨C,X,c,x,rfl,rfl⟩ := u.lift
  obtain ⟨D,Y,d,y,rfl,rfl⟩ := hy.lift
  rw [← v.bred_mul u.pos.le,
    ← u.normal.bar_mul u.pos.le ⟨c.bundle,x⟩ ⟨d.bundle,y⟩]
  apply (c.mul d).bar u.normal u.pos
  rw [W.H_mul, ← Cut.rmul_eq_mul]
  exact Cut.rmul_le_full x y

namespace Strong
variable (u : Strong v h A U)
include u

theorem len_left (b : Live v h B) (y : V ≤ B.full) :
    len (U ⊛ V) = len U * len V := by
  rw [(u.mul b).len_eq (Cut.rmul_le_full u.le y), b.len_eq y]
  obtain ⟨C,X,c,x,rfl,rfl⟩ := u.lift
  obtain ⟨D,d,rfl⟩ := b.up
  rw [c.len_bar u.normal u.pos x, u.normal.bmass_bred u.pos.le d.bundle,
    u.normal.bmass_bar_rmul u.pos.le ⟨c.bundle,x⟩ d.bundle y, ← v.bred_mul u.pos.le,
    u.normal.bmass_bred u.pos.le (c.mul d).bundle, W.r_mul]
  ring

theorem len_right (b : Live v h B) (y : V ≤ B.full) :
    len (V ⊛ U) = len V * len U := by
  rw [(b.mul u.toLive).len_eq (Cut.rmul_le_full y u.le), b.len_eq y]
  obtain ⟨C,X,c,x,rfl,rfl⟩ := u.lift
  obtain ⟨D,d,rfl⟩ := b.up
  rw [c.len_bar u.normal u.pos x, u.normal.bmass_bred u.pos.le d.bundle,
    u.normal.bmass_rmul_bar u.pos.le d.bundle y ⟨c.bundle,x⟩, ← v.bred_mul u.pos.le,
    u.normal.bmass_bred u.pos.le (d.mul c).bundle, W.r_mul]
  ring

omit [BackAPI]

theorem rmul_sup (b : Live v h B) (y : V ≤ B.full) (y' : V' ≤ B.full) :
    U ⊛ (V ⊔ V') = U ⊛ V ⊔ U ⊛ V' := by
  obtain ⟨_,_,c,x,rfl,rfl⟩ := u.lift
  obtain ⟨_,d,rfl⟩ := b.up
  exact u.normal.bar_rmul_sup u.pos.le ⟨c.bundle,x⟩ d.bundle y y'

theorem sup_rmul (b : Live v h B) (y : V ≤ B.full) (y' : V' ≤ B.full) :
    (V ⊔ V') ⊛ U = V ⊛ U ⊔ V' ⊛ U := by
  obtain ⟨_,_,c,x,rfl,rfl⟩ := u.lift
  obtain ⟨_,d,rfl⟩ := b.up
  exact u.normal.sup_rmul_bar u.pos.le d.bundle y y' ⟨c.bundle,x⟩

end Strong

namespace Live
variable (a : Live v h A) (b : Live v h B)
include a b

theorem len_left (y : V ≤ B.full) : len (A.full ⊛ V) = len V := by
  rw [a.full.len_left b y, a.len_full, one_mul]

theorem len_right (x : U ≤ A.full) : len (U ⊛ B.full) = len U := by
  rw [b.full.len_right a x, b.len_full, mul_one]

theorem gap_left (y : V ≤ B.full) (y' : V' ≤ B.full) :
    gap (A.full ⊛ V) (A.full ⊛ V') = gap V V' := by
  rw [gap, ← Cut.rmul_inf le_rfl y y',
    a.len_left b y, a.len_left b (inf_le_left.trans y), gap]

theorem gap_right (x : U ≤ A.full) (x' : U' ≤ A.full) :
    gap (U ⊛ B.full) (U' ⊛ B.full) = gap U U' := by
  rw [gap, ← Cut.inf_rmul x x' le_rfl,
    a.len_right b x, a.len_right b (inf_le_left.trans x), gap]

theorem lat_left :
    LatMapOn ⊥ B.full ⊥ (A*B).full (A.full ⊛ ·) :=
  ⟨Cut.rmul_bot _, A.full_rmul_full _,
    fun h k => Cut.rmul_inf le_rfl h.2 k.2,
    fun h k => a.full.rmul_sup b h.2 k.2⟩

theorem lat_right :
    LatMapOn ⊥ A.full ⊥ (A*B).full (· ⊛ B.full) :=
  ⟨Cut.bot_rmul _, A.full_rmul_full _,
    fun h k => Cut.inf_rmul h.2 k.2 le_rfl,
    fun h k => b.full.sup_rmul a h.2 k.2⟩

theorem stable {Λ : Type*} [Infinite Λ] {P : Λ → ℝ → W.C.Back.Cut} {c : ℝ}
    (hp : IsDFan A.full c P) (hs : ∀ g t, Strong v h A (P g t))
    (y : V ≤ B.full) :
    DFanStable (A*B).full c (fun g t => P g t ⊛ B.full) (A.full ⊛ V) := by
  have hh := hp.map (a.lat_right b) (P' := fun g t => P g t ⊛ B.full) (fun _ _ => rfl)
  apply hh.stable_of_inf (a.mul b).strict_len W.blFrac_len_bot (Cut.rmul_le_full le_rfl y)
  intro g t ht
  rw [inf_comm, Cut.exchange_rmul (hp.le g t) y,
    (hs g t).len_left b y, a.len_left b y,
    hp.rank_of_mem a.strict_len.toIsValOn W.blFrac_len_bot g ht,
    a.len_full, one_mul, mul_comm]

end Live

end OAI.NumberTheory.BSD.RADCOM.Compare

namespace OAI.NumberTheory.BSD.RADCOM.LatMapOn

theorem fSup {L M ι : Type*} [Lattice L] [Lattice M] [OrderBot L] [OrderBot M]
    {a : L} {b : M} {f : L → M} {s : Finset ι} {g : ι → L}
    (h : LatMapOn ⊥ a ⊥ b f) (hg : ∀ i ∈ s, g i ≤ a) :
    f (s.sup g) = s.sup (fun i => f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.lo
  | @insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at hg
    rw [Finset.sup_insert, h.sup ⟨bot_le,hg.1⟩ ⟨bot_le,Finset.sup_le hg.2⟩, ih hg.2,
      Finset.sup_insert]

end OAI.NumberTheory.BSD.RADCOM.LatMapOn
