module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Walls
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAssociated
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Literal kernels

Generic geometric ImgLE criteria.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.LitKernel

open Curve Curve.Kernel LitMult AG AG.Space AG.Kernel Filter

variable {E : Curve} {s : Finset ℕ} {A L M N : HMat ℕ} {x y z : LitMult E}
variable {J : Type} [Fintype J]

theorem standard (h : A.Allowed) :
    ∀ᶠ D in divFilter, (D^2 • A).Standard True color :=
  h.eventually_doubled_sq.mono fun _ h => h.standard

theorem on_nat (h : A.On s) (n : ℕ) : (n • A).On s := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.smul (n : ℝ)

theorem pos_nat (h : A.PosDefOn s) {n : ℕ} (hn : 0 < n) : (n • A).PosDefOn s := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.smul (Nat.cast_pos (α := ℝ) |>.mpr hn)

theorem eventually_thick {d : J → ℚ} (hd : ∀ j, 0 ≤ d j)
    {r} (h : ∑ j, d j ≤ r) :
    ∀ᶠ D in divFilter, ∑ j, k (d j) D ≤ k r D := by
  filter_upwards [eventually_all.mpr (fun j => eventually_k (hd j)),
    eventually_k (le_trans (Finset.sum_nonneg fun j _ => hd j) h)] with D hd' hr
  rw [← Nat.cast_le (α := ℚ), Nat.cast_sum, hr]
  simp_rw [hd']
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

structure Mult (s : Finset ℕ) (A : HMat ℕ) (x : LitMult E) : Prop where
  adm : Adm A x
  support : A.On s
  nonneg : 0 ≤ A

theorem Mult.width (h : Mult s A x) : A.Width s := ⟨h.adm.allowed,h.support⟩

theorem Mult.wall [Arithmetic] {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ}
    (hv : v.Integral True (fun _ => a) color) (hs : v.Cols s)
    (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    Mult s (r • v.sq) (wall E a v P r) where
  adm := adm_wall E hv hP hr
  support := hs.sq.rat_smul _
  nonneg := smul_nonneg hr v.sq_nonneg

theorem Mult.prod {x : J → LitMult E} {L : J → HMat ℕ}
    (h : ∀ j, Mult s (L j) (x j)) :
    Mult s (∑ j, L j) (∏ j, x j) where
  adm := Adm.prod fun j _ => (h j).adm
  support := (HMat.Width.sum fun j _ => (h j).width).on
  nonneg := Finset.sum_nonneg fun j _ => (h j).nonneg

theorem eventually_mult (hL : L.Allowed)
    (hx : ∀ᶠ D in divFilter, x D ∈ (E.dLine D L).sects) (A : HMat ℕ) :
    ∀ᶠ D in divFilter, ∀ f ∈ (E.dLine D (A-L)).sects, x D * f ∈ (E.dLine D A).sects := by
  filter_upwards [hx, E.eventually_dLine_sub (A := A) hL] with D hx e
  rw [e]
  intro f hf
  simpa using Line.mul_mem hx hf

section Cuts
variable [CubeLaw] [RR] [DivLES]

theorem img_cuts {y : J → LitMult E} {M : J → HMat ℕ}
    (hA : A.Width s)
    (hx : Mult s L x) (hy : ∀ j, Mult s (M j) (y j))
    (hp : (A - ∑ j, M j).PosDefOn s)
    (h : ∀ᶠ D in divFilter, Cuts (fun j => y j D) Finset.univ ∧
      ∀ ⦃R⦄ (P : E.world R), (∀ j, y j D P = 0) → x D P = 0) :
    ImgLE A L x M y := by
  filter_upwards [divFilter.eventually_pos, standard hA.allowed,
    eventually_mult hx.adm.allowed hx.adm.mem A,
    eventually_all.mpr (fun j => standard (hy j).adm.allowed),
    eventually_all.mpr (fun j => (hy j).adm.mem), h]
    with D hD hs hx' hM hy' h f hf
  have hp' := pos_nat hp (pow_pos hD 2)
  rw [smul_sub, Finset.smul_sum] at hp'
  obtain ⟨z,hz,e⟩ := cuts_width (I := kbI) hs (on_nat hA.on _)
    (fun j _ => hM j) (fun j _ => on_nat (hy j).support _) hp'
    (fun j _ => nsmul_nonneg (hy j).nonneg _) h.1 (fun j _ => hy' j) (hx' f hf)
    (fun _ P hh => by
      rw [Fn.mul_apply, h.2 P (fun j => hh j (Finset.mem_univ _)), zero_mul])
  refine ⟨z, fun j => ?_, e⟩
  rw [dLine, smul_sub]
  exact hz j (Finset.mem_univ _)

theorem img_two (hA : A.Width s)
    (hx : Mult s L x) (hy : Mult s M y) (hz : Mult s N z)
    (hp : (A-M-N).PosDefOn s)
    (h : ∀ᶠ D in divFilter, Two (y D) (z D) ∧
      ∀ ⦃R⦄ (P : E.world R), y D P = 0 → z D P = 0 → x D P = 0) :
    ImgLE A L x ![M,N] ![y,z] := by
  filter_upwards [divFilter.eventually_pos, standard hA.allowed,
    eventually_mult hx.adm.allowed hx.adm.mem A,
    standard hy.adm.allowed, standard hz.adm.allowed,
    hy.adm.mem, hz.adm.mem, h]
    with D hD hs hx' hM hN hy' hz' h f hf
  have hp' := pos_nat hp (pow_pos hD 2)
  rw [smul_sub, smul_sub] at hp'
  obtain ⟨a,ha,b,hb,e⟩ := h.1.width (I := kbI) hs (on_nat hA.on _)
    hM (on_nat hy.support _) hN (on_nat hz.support _) hp'
    (nsmul_nonneg hy.nonneg _) (nsmul_nonneg hz.nonneg _) hy' hz' (hx' f hf)
    (fun _ P h1 h2 => by rw [Fn.mul_apply, h.2 P h1 h2, zero_mul])
  refine ⟨![a,b], fun j => ?_, by rw [Fin.sum_univ_two]; exact e⟩
  rw [dLine, smul_sub]
  fin_cases j
  · exact ha
  · exact hb

end Cuts

section Match

open CategoryTheory
variable {a : Color}

/-- Row sends a tuple to given target. -/
def Sends (v : QRow ℕ) (P : (a.curve E).Point KB) {R} (x : E.world R) : Prop :=
  E.row kbI a color v x = P.toProj.map (algebraMap KB R)

theorem sends_iff (v : QRow ℕ) (P : (a.curve E).Point KB) {R} (x : E.world R) :
    Sends v P x ↔ param E a v P x = 0 := by
  rw [param_eq, Hom.comap_apply, zAt_eq_zero]
  rfl

/-- Rectangle of walls implies target wall. -/
theorem rect [Nonempty J]
    {v : QRow ℕ} {P : (a.curve E).Point KB} {r : ℕ}
    {u : J → QRow ℕ} {g : J → (a.curve E).Point KB} {d : J → ℕ}
    {w : E.world.Fn} {W : J → E.world.Fn}
    (hw : Associated w (param E a v P ^ r))
    (hW : ∀ j, Associated (W j) (param E a (u j) (g j) ^ d j))
    (hr : ∑ j, d j ≤ r)
    (h : ∀ ⦃R⦄ (x : E.world R), (∀ j, Sends (u j) (g j) x) → Sends v P x)
    {R} (x : E.world R) (hx : ∀ j, W j x = 0) :
    w x = 0 := by
  let L (v : QRow ℕ) (P : (a.curve E).Point KB) :=
    ((a.curve E).thetaAt P.toProj).pull (E.row kbI a color v)
  have hm (v : QRow ℕ) (P : (a.curve E).Point KB) :
      param E a v P ∈ (L v P).sects := by
    rw [param_eq]
    exact Line.comap_mem _ _ (zAt_mem ..)
  refine zero_pow_dvd hw.symm.dvd (thick (L := fun j => L (u j) (g j))
    (u := fun j => param E a (u j) (g j))
    (fun j _ => hm _ _) (hm _ _) ?_ hr (.inl Finset.univ_nonempty)
    (fun j _ => nil_of_wall (hW j) (hx j)))
  intro S y hy
  exact (sends_iff ..).mp (h y fun j => (sends_iff ..).mpr (hy j (Finset.mem_univ _)))

end Match

/-! ## Single wall service -/

theorem singleWall [RR] [DivLES] [Arithmetic] : SingleWall where
  imgLE := by
    intro E A L m a v P r _ hL hv hv1 hP hr hm h
    obtain ⟨i,hi⟩ := hv1
    have had := adm_wall E hv hP hr
    filter_upwards [eventually_mult hL hm A, standard had.allowed, had.mem,
      wall_associated E hv hP hr, h] with D hm hs hw hu h f hf
    rw [param_eq] at hu
    have hc := cartier_direction (dir_additive ..) (moved_row hv hi hu)
    obtain ⟨z,hz,e⟩ := divide_width (I := kbI) hs hw hc (hm f hf)
      (fun _ x hx => by rw [Fn.mul_apply, h x hx, zero_mul])
    refine ⟨fun _ => z, fun _ => ?_, by simpa using e⟩
    rw [dLine, smul_sub]
    exact hz

end OAI.NumberTheory.BSD.RADCOM.LitKernel
