module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Dup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Zip

/-!
# Tensoring a horizontal quotient by a spectator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat


variable {A B : Arith} {P U V Z : Glass A}

namespace Link

/-- Leakage formula for the quotient tensor a spectator. -/
def Spectator (L : Link U V B) (K : Link (P ⧓ U) (P ⧓ V) B) : Prop :=
  ∀ x a y b, dirDist (K.src (x ⊠ a)) (K.tgt (y ⊞ₑ b)) =
    dirDist x y * dirDist (L.src a) (L.tgt b)

namespace Spectator
variable {L : Link U V B} {K : Link (P ⧓ U) (P ⧓ V) B} (h : L.Spectator K)
include h
variable {a : Cut U} {b : Cut V}

theorem rc_sends (g : L.Sends a b) : K.Sends (rc P a) (rc P b) := by
  rw [Sends,← dirDist_eq_zero,← top_rect,rc,h,dirDist_of_le g.le,mul_zero]

theorem lc_sends (x : Cut P) : K.Sends (lc x U) (lc x V) := by
  rw [Sends,← dirDist_eq_zero,← rect_top,lc,h,dirDist_self,zero_mul]

theorem rect_sends (x : Cut P) (g : L.Sends a b) : K.Sends (x ⊠ a) (x ⊠ b) :=
  (h.lc_sends x).inf (h.rc_sends g)

theorem img_rect (x a) : K.img (x ⊠ a) = size x * L.img a := by
  simpa [img,ker] using h x a ⊥ ⊥

theorem lc_onto (x : Cut P) : K.Onto (lc x U) (lc x V) :=
  (h.lc_sends x).onto (by rw [← rect_top,h.img_rect,L.img_top,size_lc])

theorem rect_defc (x : Cut P) (g : L.Sends a b) :
    K.defc (x ⊠ a) (x ⊠ b) = size x * L.defc a b := by
  rw [(h.rect_sends x g).defc,h.img_rect,size_rect,g.defc,mul_sub]

theorem rc_back (g : L.Back a b) : K.Back (rc P a) (rc P b) :=
  (h.rc_sends g.sends).back (by rw [cod_rc,g.cod,cod_rc])

theorem rc_kernel (g : L.Back a ⊥) : K.Back (rc P a) ⊥ := by
  simpa using h.rc_back g

end Spectator
end Link

variable {m : Scale} (S : Seam m U V)

namespace Frame

/-- Attach a spectator, term by term. -/
def watch (P : Glass A) : Seam m (P ⧓ U) V where
  d n := rass ((⊤ : Cut P) ⊠ S.d n)
  free n := (free_top.rect (S.free n)).rass
  small := by
    obtain ⟨r,h⟩ := S.small
    simp only [size_rass,size_rect]
    exact ⟨_,h.const_mul _⟩

variable [Gigs A]

lemma watch_dr (z : Cut P) (x y : Series (U ⧓ V)) :
    dirDist (res (S.watch P) (fun n => rass (z ⊞ₑ x n)))
        (res (S.watch P) (fun n => rass (z ⊞ₑ y n))) =
      cod z * dirDist (res S x) (res S y) := by
  apply ((S.watch P).dr _ _).eq
  refine ((S.dr x y).const_mul _).congr ?_
  filter_upwards with n
  dsimp only [watch]
  rw [← rass_inf, dirDist_rass, rect_inf_plus, top_inf_eq, sup_comm,
    dirDist_sup_of_le _ (rect_le_plus_of_left le_rfl), dirDist_rect_plus, top_dirDist]

lemma watch_eq (z : Cut P) {x y} (e : res S x = res S y) :
    res (S.watch P) (fun n => rass (z ⊞ₑ x n)) =
        res (S.watch P) (fun n => rass (z ⊞ₑ y n)) := by
  rw [← dist_eq_zero,dist_eq_dirDist_add,watch_dr,watch_dr,e,
    dirDist_self,mul_zero,add_zero]

lemma watch_rect (w z : Cut P) (x y : Series (U ⧓ V)) :
    dirDist (res (S.watch P) (fun n => rass (w ⊠ x n)))
        (res (S.watch P) (fun n => rass (z ⊞ₑ y n))) =
      dirDist w z * dirDist (res S x) (res S y) := by
  apply ((S.watch P).dr _ _).eq
  refine ((S.dr x y).const_mul _).congr ?_
  filter_upwards with n
  dsimp only [watch]
  rw [← rass_inf, dirDist_rass, ← rect_inf,top_inf_eq,dirDist_rect_plus]

lemma LFill.watch {S : Seam m U V} {r} (h : S.LFill r) (P : Glass A) :
    (S.watch P).LFill r := by
  refine ⟨h.scale, ?_⟩
  have e := S.watch_dr (⊥ : Cut P) (fun _ => ⊤) (fun n => ⊥ ⊞ₑ r n)
  rw [dim_pair,← h.fill]
  simpa [res_top,Lc,cap] using e

end Frame

lemma pre_watch (f : Drop U Z) (x : Cut (Z ⧓ V)) (z : Cut P) :
    pre (across (reflDrop P ⧓ₑ f) V) (rass (z ⊞ₑ x)) =
      rass (z ⊞ₑ pre (across f V) x) := by
  rw [across, ← rass_pre_pair,pre_pair_plus,pre_refl]

variable [Gigs A] {S} {T : Seam m Z V} {r : Series V} {f : Drop U Z}

namespace Dup
variable (D : Dup S T r f)
include D

theorem watch (P : Glass A) :
    Dup (S.watch P) (T.watch P) r (reflDrop P ⧓ₑ f) where
  fill := D.fill.watch P
  cheap := D.cheap
  onto n := by
    dsimp only [Frame.watch]
    simp only [top_rect,rc,pre_watch,D.onto n,plus_sup_right,rass_sup]
    congr 1
    simpa using (pre_watch (V := V) f ⊥ (⊥ : Cut P)).symm
  kernel := by
    have e := S.watch_eq (⊥ : Cut P) D.kernel
    rw [pre_pair_bot,pre_refl]
    simpa [Frame.Lc,Frame.cap] using e

lemma watch_plus (z : Cut P) {x p} (e : D.chart x = res T p) :
    (D.watch P).chart (z ⊞ₑ x) = res (T.watch P) (fun n => rass (z ⊞ₑ p n)) := by
  rw [← pre_eq_pre (D.watch P).onto.drop,(D.watch P).pre_chart,(D.watch P).onto.pre_res]
  rw [← pre_eq_pre D.onto.drop,D.pre_chart,D.onto.pre_res] at e
  simp only [pre_watch]
  simpa only [rass_plus,Frame.Lc,Frame.cap] using S.watch_eq z e

lemma watch_rect (z : Cut P) {x p} (e : D.chart x = res T p) :
    (D.watch P).chart (z ⊠ x) = res (T.watch P) (fun n => rass (z ⊠ p n)) := by
  have b : D.chart ⊥ = res T (fun _ => ⊥) := by rw [D.full,res_bot]
  simp only [rect,lc,rc,rass_inf,res_inf]
  rw [Lens.inf,D.watch_plus _ e,D.watch_plus _ b]

lemma spectator {k} (h : T.LFill k) (P : Glass A) :
    (D.link h).Spectator ((D.watch P).link (h.watch P)) := by
  intro z x w y
  obtain ⟨p,e,-⟩ := D.represent (x := x) (z := fun _ => ⊤) (by rw [res_top]; exact le_top)
  change dirDist ((D.watch P).chart _) ((T.watch P).Lc k _) =
    _ * dirDist (D.chart x) (T.Lc k y)
  rw [D.watch_rect z e,e]
  simpa only [rass_plus,Frame.Lc,Frame.cap] using T.watch_rect z w p (fun n => y ⊞ₑ k n)

end Dup

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
