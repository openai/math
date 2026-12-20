module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Roll

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

/-- After stacking pivot sectors. Mass now comparable to length
(within distortions moderate at pebble), ready to reset empty to zero. -/
structure Dock (f : Menu A) (X : Board A V) (m : G.R) (s : HFinset A) : Prop where
  surf : Surf beach f X m
  ground : Ground X
  weight : Mild pebble m V.dim
  heavy : ¬ Small pebble m V.dim
  signal : ∃ i : A, ¬ Small pebble m (d2 (X {i}) (X ∅))
  flat : ∀ a b c d, Away s a b c d → Small beach m (gap (X a) (X b) (X c) (X d))

variable {s : HFinset A} {i : A} {K : NSA.Obj.{0}} [ledgerD.Small K] [G.Small K]
variable [Nonempty K] {t : K → V.Sector}

theorem Roll.dock {O} (st : Stack O V) (h : Surf wave f X m) (b : Ground X)
    (r : Roll X m s i t) :
    ∃ (W : C.Obj) (Y : Board A W) (n : G.R), Stack O W ∧ Dock f Y n s := by
  have lx : Legal X := h.legal
  have lt : Legal t := r.legal
  let W := Πₕ j, (t j).obj
  let F (x : V.Flag) : W.Flag := Flag.pi (fun j => (t j).see x)
  let Y a x := F (X a x)
  let p := G.res (hcard K)
  have dim : W.dim = p * ravg (fun j => wt (t j)) :=
    (dim_pi _ (by legal)).trans (sum_card _)
  have within {c : ℝˢ} {x : V.Flag} (w : x.Within (-c) c) : (F x).Within (-c) c :=
    Flag.within_pi (fun _ => w.map _)
  have ge : 1 ≤ p := one_copies
  have pn : 0 < p := by positivity
  have fl : Float F p := by
    refine ⟨by legal,?_,ge,?_,?_,fun a ma na => ⟨a,ma,na,fun _ => within⟩⟩
    · unfold p; rtrop only [ledgerD.small_mod K,h.coarse]
    · rw [dim]; apply mul_le_mul_of_nonneg_left _ pn.le
      focus_sum; intro; exact sector_dim _
    intro x y u; unfold F p
    rw [Flag.excess_pi,sum_card _]; apply mul_le_mul_of_nonneg_left _ pn.le
    focus_sum; intro; exact r.tight ..
  refine ⟨W,Y,p*m,st.sectors t,fl.surf h (by trop),fun x => within (b x),
    ?_,?_,⟨i,?_⟩,?_⟩

  · unfold Mild; rw [dim,mul_div_mul_left _ _ pn.ne']; exact r.weight
  · unfold Small; rw [dim,mul_div_mul_left _ _ pn.ne']; exact r.heavy
  · have eq : d2 (Y {i}) (Y ∅) = p * ravg (fun j => tick X i (t j)) := by
      unfold tick; rw [ravg_swap _]; unfold d2
      focus_sum; intro; unfold Y F e
      rw [Flag.d_sq_pi]; exact sum_card _
    unfold Small; rw [eq,mul_div_mul_left _ _ pn.ne']; exact r.signal
  intro a b c d away
  have eq : gap (Y a) (Y b) (Y c) (Y d) = p * ravg (fun j => rock X a b c d (t j)) := by
    unfold rock; rw [ravg_swap _]; unfold gap d2
    focus_sum; intro x
    change (Y a x).quadGap _ _ _ = _
    unfold Y F; rw [Flag.quadGap_pi]; exact sum_card _
  unfold Small; rw [eq,mul_div_mul_left _ _ pn.ne']; exact r.flat _ _ _ _ away
