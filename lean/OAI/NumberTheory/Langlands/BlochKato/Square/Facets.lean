module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Portal
public import OAI.NumberTheory.Langlands.BlochKato.Square.Station
import OAI.NumberTheory.Langlands.BlochKato.Square.InteractionSplit

/-!
# Corner splitting via raw assay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

theorem build_from_integral {D : DivSys} (F : Fam D) (H : F → Prop)
    (int : ∀ x ≤ F.scalar 0, H x)
    (cut : ∀ p x, H x → H (F.cut p x))
    (join : ∀ {ι : Type} (x : ι → F), (∀ i, H (x i)) → H (⨆ i, x i))
    (x : F) : H x := by
  rw [← F.exhaust_inf x]
  refine join _ fun p => ?_
  rw [← F.cut_cut_neg p (x ⊓ _)]
  apply cut; apply int
  rw [F.cut_le_iff,neg_neg,F.cut_scalar,add_zero]
  exact inf_le_right

theorem split_integral {D : DivSys} (F : Fam D) (p q r : D.pr)
    (int : ∀ x ≤ F.scalar 0, F.cut p x ≤ F.cut q x ⊔ F.cut r x) :
    ShiftSplit (fun d => F.cut d) p q r := by
  refine build_from_integral F _ int ?_ ?_
  · intro d x h
    beta_reduce
    rw [F.cut_comm p,F.cut_comm q,F.cut_comm r, ← map_sup]
    exact (F.cut d).monotone h
  · intro _ x h
    beta_reduce
    rw [map_iSup,map_iSup,map_iSup]
    exact iSup_le fun i => (h i).trans (sup_le_sup (le_iSup (fun j => F.cut q (x j)) i) (le_iSup (fun j => F.cut r (x j)) i))

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {K K' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y : Fronds A}
variable {B : Surface G}
variable {p : Nat.Primes} {T : Source A B}
variable  {L : Grove T.orchard} {F : Fam B.D}

private abbrev shine (T : Source A B) (p : B.D.pr) := T.C.shift (T.palette.ink p) ⊤

namespace Station

variable (z : Station L F)
include z

private theorem split {p q r : B.D.pr} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (dq : B.D.deg q ≤ B.D.deg p) (dr : B.D.deg r ≤ B.D.deg p)
    (h : ∀ w : Width, B.D.deg p ≤ w → shine T p w ≤ shine T q w ⊔ shine T r w) :
    ShiftSplit (fun d => F.cut d) p q r := by
  apply split_integral
  intro x hx
  have j {d} (hd : 0 ≤ d) : F.cut d x ≤ F.scalar 0 :=
    (F.cut_anti hd x).trans (by simpa using hx)
  rw [← z.le_iff (j hp),z.view_sup (j hq) (j hr),
    z.view_cut hp hx,z.view_cut hq hx,z.view_cut hr hx]
  let i := T.palette.ink
  have eq {d} (hd : 0 ≤ d) : T.C.wt (i d) = B.D.deg d := T.palette.wt hd
  apply T.book.action.split_nat (i p) (i q) (i r) _ _ _ (z.nat x)
  · rwa [eq hp,eq hq]
  · rwa [eq hp,eq hr]
  · intro d k
    rw [eq hp]
    exact h _ (le_add_of_nonneg_right (fun i => (k i).le))


omit z in
private theorem ax_le {x y} (i) (h : B.mass x ≤ B.mass y) :
    B.D.deg (B.ax i x) ≤ B.D.deg (B.ax i y) := by
  intro j
  cases i <;> cases j <;> simp [wp,h]

private theorem axis (i) {d a b} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ⊓ b = 0) (h : B.mass a + B.mass b < B.mass d) :
    ShiftSplit (fun d => F.cut d) (B.ax i d) (B.ax i a) (B.ax i b) := by
  have m := B.mass_nonneg ha
  have n := B.mass_nonneg hb
  have u : 0 ≤ B.ax i a := by simpa
  have v : 0 ≤ B.ax i b := by simpa
  refine z.split (by simpa) u v (ax_le _ (by linarith)) (ax_le _ (by linarith)) ?_
  intro w l
  apply le_trans le_top
  suffices shine T (B.ax i a) w ⊔ shine T (B.ax i b) w = ⊤ by rw [this]
  have s := congrFun (T.spans u v (by simp [← map_inf,hab])) w
  rw [Pi.inf_apply] at s
  apply eq_of_le_of_rk_ge le_top
  apply add_le_add_iff_right (rk (shine T (B.ax i a) w ⊓ shine T (B.ax i b) w)) |>.mp
  rw [Ranked.rk_sup_add_rk_inf]
  unfold shine
  rw [← s]
  rw [T.C.rk_shift',T.C.rk_shift',T.C.rk_shift',
    T.palette.add u v,map_add,T.palette.wt u,T.palette.wt v]
  rw [Pi.top_apply,Pi.top_apply,Pi.top_apply,T.C.b.whole,T.C.b.whole,T.C.b.whole,T.C.b.whole]
  simp only [Surface.coe_ax,Surface.deg_axis,wp_add,vol_eq i, Pi.sub_apply, wp_self, wp_not, zero_add, sub_zero]
  have hi : B.mass d ≤ w i := by simpa using l i
  rw [max_eq_left (by linarith : 0 ≤ w i),
    max_eq_left (by linarith : 0 ≤ w i - (B.mass a+B.mass b)),
    max_eq_left (by linarith : 0 ≤ w i - B.mass a),
    max_eq_left (by linarith : 0 ≤ w i - B.mass b)]
  exact le_of_eq (by ring)

private theorem rectangle {f : B.score.null} (hf : 0 ≤ f)
    {d e a b} (hd : 0 ≤ d) (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : B.mass a ≤ B.mass d) (v : B.mass b ≤ B.mass e)
    (h : ∀ P, T.sp.cyl P false a ⊓ T.sp.cyl P true b ≤ P.triAge A f) :
    ShiftSplit (fun d => F.cut d) (B.ax false d+B.ax true e+B.relP f)
      (B.ax false a) (B.ax true b) := by
  have d0 : 0 ≤ B.ax false d := by simpa
  have e0 : 0 ≤ B.ax true e := by simpa
  have a0 : 0 ≤ B.ax false a := by simpa
  have b0 : 0 ≤ B.ax true b := by simpa
  have f0 : 0 ≤ B.relP f := B.rel_nonneg.mpr hf
  refine z.split (add_nonneg (add_nonneg d0 e0) f0) a0 b0 ?_ ?_ ?_
  · refine (ax_le false u).trans ?_
    rw [Submodule.coe_add,Submodule.coe_add,map_add,map_add]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (B.D.deg_nonneg e0)) (B.D.deg_nonneg f0)
  · refine (ax_le true v).trans ?_
    rw [Submodule.coe_add,Submodule.coe_add,map_add,map_add]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (B.D.deg_nonneg d0)) (B.D.deg_nonneg f0)
  · intro w _
    have m : shine T (B.relP f) ≤ shine T (B.ax false a) ⊔ shine T (B.ax true b) := by
      apply fronds_le.mpr
      intro P p
      unfold shine
      rw [ev_sup,T.shadow_ink a0,T.shadow_ink b0,T.shadow_ink f0, ev_shadow,ev_shadow,ev_shadow]
      simp only [Surface.coe_ax,Surface.coe_relP,Source.mark_axis,Source.mark_rel,
        Post.compound_singleAxis,Post.compound_rel]
      exact h P
    unfold shine
    rw [add_comm,T.palette.add f0 (add_nonneg d0 e0),T.C.add]
    exact le_trans (T.C.mono _ le_top w) (m w)

end Station

theorem Portal.split (r : Portal T p) {F' : Fam (B.corner p).D}
    (k : Station r.src.orchard.allNatural F') :
    SplitRules B p (fun d => F'.cut d) where
  axis := k.axis
  rectangle _ hf _ _ hs ht _ _ ha hb h _ _ hd he u v :=
    k.rectangle hf hd he ((B.patch hs).nonneg ha.le) ((B.patch ht).nonneg hb.le)
      u.le v.le (fun P => r.contact P _ hf hs ht ha hb h)

end OAI.NumberTheory.Langlands.BlochKato.Square
