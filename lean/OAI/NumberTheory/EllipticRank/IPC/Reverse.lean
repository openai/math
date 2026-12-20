module

public import OAI.NumberTheory.EllipticRank.IPC.Mist
public import OAI.NumberTheory.EllipticRank.LEX.Bounce
public import OAI.NumberTheory.EllipticRank.Inv.Pay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Ready

variable (R : D.Ready) {α : Shape P.g}

lemma trampoline (R : D.Ready) (h : α.vol ≤ P.s.H) (f)
    {x} (hx : D.machine.Typed α x) {b : ℝ} (hb : |b| ≤ 1) :
    Trampoline f (D.machine.dummy α) x (D.machine.T f α x)
      (fun z => D.machine.T f α z.sym)
      (D.machine.delay * b) b α.vol (P.s.fee α.vol) (2 * P.s.dust) where
  xknown := R.works.known _ _ _ hx
  pknown z := R.works.known _ _ _ (R.works.dummy_typed _ z)
  copy z τ := by
    simpa using R.works.capacity _ _ (R.typed_add hx (R.works.dummy_typed _ z))
      0 1 zero_le_one τ
  active z ne := R.active α h f z ne
  forward z τ := by
    have hz := R.works.dummy_typed α z
    exact (R.T_add f hx hz).symm.tap
      ((R.forward α h f _ (R.typed_add hx hz) 1 b τ).mono
        (mul_le_mul_of_nonneg_right (by rw [abs_one];linarith only [hb]) (by pay)))
  up z τ := by
    have j := R.forward α h f _ (R.works.dummy_typed _ z) 1 0 τ
    rw [add_zero,mul_zero,abs_one,abs_zero] at j
    exact j.mono (by pay)
  down z τ := by
    have j := R.forward α h f _ (R.works.dummy_typed _ z) (-1) (-b) τ

    rw [← neg_add,mul_neg,abs_neg,abs_neg,abs_one] at j
    exact j.mono (mul_le_mul_of_nonneg_right (by linarith only [hb]) (by pay))

lemma reverse (R : D.Ready) (h : α.vol ≤ P.s.H) {x} (hx : D.machine.Typed α x)
    {τ : E.Trace} {G} (g : τ.Good G) (l : τ.Live G x)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G x ≤ (τ.enlarge {f.root}).H (G + tap f.sym) (D.machine.T f α x) +
      7 * P.s.fee α.vol := by
  have b := (R.trampoline h f hx (b := 0) (by norm_num)).bounce τ m
    (G.stamp 0) (g.read l 0)
  rw [mul_zero, zero_mul,add_zero,add_zero] at b
  change τ.H G x ≤ _ at b
  refine b.trans (add_le_add ?_ (by pay [α.vol_nonneg]))
  let B := G + tap f.sym
  have k := f.add_good g m 0
  have i := Live.enlarge_left l {f.root} (tap f.sym)
  have j : (τ.enlarge {f.root}).Live B (D.machine.T f α x) :=
    (R.works.known _ _ _ hx _).trans (.add i (.le Test.snd_le))
  rw [add_right_comm _ (tap x), add_right_comm _ (tap x)]
  have eq : G.stamp 0 + tap f.sym = B.stamp 0 := by simp [B]
  rw [eq]
  exact ((k.H_bid j).free (Live.at_depth i 0) Test.fst_le).cold
    ((k.read j 1).tap (i.trans (.blind (by simp))) 0)

lemma reverse_diff (R : D.Ready) (h : α.vol ≤ P.s.H)
    {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed α y)
    {τ : E.Trace} {G} (g : τ.Good G) (lx : τ.Live G x) (ly : τ.Live G y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G (x-y) ≤
      (τ.enlarge {f.root}).H (G + tap f.sym) (D.machine.T f α x - D.machine.T f α y) +
      7 * P.s.fee α.vol := by
  have t {z} (hz : D.machine.Typed α z) (l : τ.Live G z) :
      (τ.enlarge {f.root}).Live (G + tap f.sym) (D.machine.T f α z) :=
    (R.works.known _ _ _ hz _).trans (.add (Live.enlarge_left l _ _) (.le Test.snd_le))
  have u := R.typed_sub hx hy
  have v : τ.Live G (x-y) := Live.map₂ lx ly (· - ·)
  exact (R.reverse h u g v m).trans (add_le_add
    ((R.T_sub f hx hy).H (f.add_good g m _) (t u v) (Live.map₂ (t hx lx) (t hy ly) (· - ·))).le le_rfl)

end Ready
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
