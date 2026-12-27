module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Fade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ColorGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord

/-!
# Splitting the color restrictions
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5

variable {I : Type} {C : Type*} [Category* C] [Preadditive C] [Price C]
variable {u : I → ℝ} {X A B Y D E : I → C}

/-- Split a pair of arrows with Cheap left inverse. -/
def Jaw (u : I → ℝ) (a : ∀ i, X i ⟶ A i) (b : ∀ i, X i ⟶ B i) : Prop :=
  ∃ (s : ∀ i, A i ⟶ X i) (t : ∀ i, B i ⟶ X i),
    Deal .lin u s ∧ Deal .lin u t ∧
      ∀ i, a i ≫ s i + b i ≫ t i = 𝟙 _

lemma Jaw.square {a : ∀ i, X i ⟶ A i} {b : ∀ i, X i ⟶ B i}
    {d : ∀ i, Y i ⟶ D i} {e : ∀ i, Y i ⟶ E i}
    (j : Jaw u a b)
    (x : ∀ i, X i = Y i) (l : ∀ i, A i = D i) (r : ∀ i, B i = E i)
    (h : ∀ i, a i ≫ eqToHom (l i) = eqToHom (x i) ≫ d i)
    (k : ∀ i, b i ≫ eqToHom (r i) = eqToHom (x i) ≫ e i) :
    Jaw u d e := by
  obtain rfl : X = Y := funext x
  obtain rfl : A = D := funext l
  obtain rfl : B = E := funext r
  simp at h k
  exact funext h ▸ funext k ▸ j

end BSD.P5

namespace BSD.P4.Ribbon
open P5 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2

lemma green_restrict (x : Ribbon) (j : ℝ) (s : ℤˣ) : x.Restrict (x.green j s) :=
  ⟨(x.green_shrink j s).le,rfl,rfl,le_rfl⟩

lemma green_target (x : Ribbon) (j i : ℝ) (s : ℤˣ) (h : i ≠ j) :
    (x.green j s).target i = x.target i := by
  rw [target,target,green_spoke,ite_eq_right h]
  rfl

lemma ghost_green (x : Ribbon) (j : ℝ) (s : ℤˣ) (v : Place ℚ) :
    (x.green j s).ghost v {j} = (x.ghost v {j}).green j s := by
  refine Ribbon.ext rfl ?_ rfl rfl
  change _ = (x.ghost v {j}).base
  funext i
  by_cases h : i ∈ ({j} : Set ℝ)
  · rw [ghost_base_in _ _ h,ghost_base_in _ _ h]
    rfl
  exact ghost_base_eq_off (X:=x.green j s) (Y:=x) v (fun _ _ => rfl) (fun _ => x.green_target j _ s) h

variable {I : Type} {C : Context} {X : I → Ribbon} {u : I → ℝ} {z : I → Zone}
variable {S : I → Set ℝ}

noncomputable abbrev teeth (X : I → Ribbon) (j : I → ℝ) (s : ℤˣ) (i : I) : Ribbon :=
  (X i).green (j i) s

noncomputable abbrev bite (C : Context) (X : I → Ribbon) (z : I → Zone)
    (j : I → ℝ) (s : ℤˣ) (i : I) :=
  bandRes C (X i) (teeth X j s i) (z i)

variable {j : I → ℝ}

-- Compact splitting lemma, via wire boxes.
private lemma Pocket.teeth_promo {b : Budget I}
    (hx : Pocket C b S X) (hy : ∀ s, Pocket C b S (teeth X j s))
    (hz : Zone.Small b.u z)
    (a : ∀ i, j i ∈ (X i).leaves)
    {G : I → Pole} (ctrl : Controlled b.u G)
    (guard : ∀ i,
      Guards (Rx.ofSeam (((X i).star.spoke (j i)).green 1).seam)
        (Rx.ofSeam (((X i).star.spoke (j i)).green (-1)).seam) (G i) ∧
      apart (G i) (Pole.atBase (z i).v)) :
    PromoPair C b S (bite C X z j 1) (bite C X z j (-1)) := by
  have eq (s) : bite C X z j s = fun i =>
      paintBand C (X i) (teeth X j s i) (z i).v (z i).k (z i).l := by
    funext i
    have r : Restrict (X i) (teeth X j s i) := green_restrict ..
    rw [bite,(r.tight (hx.valid i) ((hy s).valid i) _).bandRes_eq]
    exact r.res_app (hx.valid i) ((hy s).valid i) ..
  rw [eq, eq (-1)]
  refine promo_halves hx.toCtrl (hy 1).toCtrl (hy (-1)).toCtrl
    (.inr (by simp [hx.scalar])) hx.bounds hx.axes hx.support
    j ⟨_,ctrl⟩ ⟨_,hz.size⟩ ⟨_,hz.k⟩ ⟨_,hz.l⟩ ?_
  intro i
  refine ⟨a i,green_shrink ..,green_shrink ..,
    fun _ _ n => by simp [teeth,green_spoke,n],
    fun _ _ n => by simp [teeth,green_spoke,n],?_,?_,(guard i).2⟩
  · simpa only [teeth,green_spoke_eq] using ((hx.valid i).spoke (a i)).seam_green.symm
  · simpa only [teeth,green_spoke_eq] using (guard i).1

namespace Carve

variable {D : I → C.R.Rect} (x : Carve C u S D X)

include x

lemma teeth_carve (j : I → ℝ) (s : ℤˣ) :
    Carve C u S D (teeth X j s) := by
  exact x.of (x.toSkinny.green j s) x.face (fun _ _ _ => rfl)

lemma map_res {Y : I → Ribbon} (y : Carve C u S D Y)
    (i) (w : Restrict (trunk C X S i) (trunk C Y S i))
    (r : Restrict (X i) (Y i)) (Z : Zone) :
    x.map y i (bandRes C (trunk C X S i) (trunk C Y S i) Z) =
      bandRes C (X i) (Y i) Z := by
  rw [(r.tight (x.valid i) (y.valid i) Z.v).bandRes_eq,
      (w.tight (x.trunk_skinny.valid i) (y.trunk_skinny.valid i) Z.v).bandRes_eq]
  exact ((w.switch.moves_same (x.more i) (y.more i)).band Z.v).app _ _

lemma map_bite (z : I → Zone) (j : I → ℝ) (s i) :
    x.map (x.teeth_carve j s) i (bite C (trunk C X S) z j s i) =
      bite C X z j s i :=
  x.map_res (x.teeth_carve j s) i (green_restrict _ _ s) (green_restrict _ _ s) _

lemma jaw (hz : Zone.Small u z) (a : ∀ i, j i ∈ (X i).leaves)
    (p : I → Nat.Primes) (ep : ∀ i, (z i).v = .finite (ratPlace (p i)))
    (odd : ∀ i, (p i).val ≠ 2) (short : ∀ i, (X i).ShortAt (p i)) :
    Jaw u (bite C X z j 1) (bite C X z j (-1)) := by
  let ty s := x.teeth_carve j s
  obtain ⟨G,c,g⟩ := (x.pocket.toCtrl.toGeo.spoke a).guard_green p odd
    (fun i => short i (j i) (a i))
  obtain ⟨h,h',s,t,b,d,e⟩ := x.pocket.teeth_promo (fun s => (ty s).pocket)
    (hz.mono (Budget.quick_speed _)) a c (fun i => by rw [ep]; exact g i)
  refine ⟨_,_,(ty 1).promo x hz.size hz.k hz.l b,(ty (-1)).promo x hz.size hz.k hz.l d,
    fun i => ?_⟩
  rw [← x.map_bite, ← x.map_bite z j (-1) i,
    x.map_comp (ty 1) x i (h.over i), x.map_comp (ty (-1)) x i (h'.over i),
    ← map_add]
  exact (congrArg (x.map x i) (e i).total).trans (x.map_id i)

end Carve

namespace Skinny

lemma tight_green (x : Skinny C u X) (j : I → ℝ) (s : ℤˣ) (i v) :
    StrictLink C (X i) (teeth X j s i) v :=
  (green_restrict ..).tight (x.valid i) ((x.green j s).valid i) v

lemma jaw (x : Skinny C u X)
    (hz : Zone.Small u z) (a : ∀ i, j i ∈ (X i).leaves)
    (p : I → Nat.Primes) (ep : ∀ i, (z i).v = .finite (ratPlace (p i)))
    (odd : ∀ i, (p i).val ≠ 2) (short : ∀ i, (X i).ShortAt (p i)) :
    Jaw u (bite C X z j 1) (bite C X z j (-1)) := by
  let Y i := (X i).ghost (z i).v {j i}
  have leaf i k : k ∈ (Y i).leaves ↔ k ∈ (X i).leaves ∧ k ∈ ({j i} : Set ℝ) := by
    rw [mem_leaves, mem_leaves]
    exact leaf_keep ..
  have y : Skinny C u Y := x.ghost _ _
  obtain ⟨_,_,h⟩ := y.exists_carve
    ((BoundedCard.ofSingle j).mono fun i _ l => ((leaf i _).mp l).2)
  have J := h.jaw hz (fun i => (leaf i _).mpr ⟨a i,rfl⟩) p ep odd
    (fun i k l => short i k ((leaf i k).mp l).1)
  have c i := (x.valid i).ghost_coincide (z i).v {j i}
  have d s i : Coincide C (teeth Y j s i) (teeth X j s i) (z i).v := by
    dsimp only [teeth,Y]; rw [← ghost_green]
    exact ((x.green j s).valid i).ghost_coincide _ _
  have S s i :
      bite C Y z j s i ≫ eqToHom ((d s i).obj (z i)) =
        eqToHom ((c i).obj (z i)) ≫ bite C X z j s i := by
    rw [← (d s i).eq, ← (c i).eq]
    exact (y.tight_green j s i _).comm (z i) (d s i).tight (c i).tight (x.tight_green j s i _)
  exact J.square _ _ _ (S 1) (S (-1))

end Skinny
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
