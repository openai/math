module
public import OAI.NumberTheory.EllipticRank.XTR.Vertical
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Join
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- Nonnegative version. -/
def toll (x : V.Sector) := max (v.slack x) 0

@[legal] theorem legal_toll : Legal v.toll := by unfold toll; legal
theorem toll_nonneg (x) : 0 ≤ v.toll x := le_max_right ..

theorem toll_comp (x y) :
    v.toll (x ⊓ y) + v.toll (x ⊔ y) ≤ₐ[H.res G.v] v.toll x + v.toll y := by
  unfold toll; rtrop only [v.sl_inf_sup x y,v.sl_nn (x ⊓ y),v.sl_nn (x ⊔ y),v.fine]

variable {x y : V.Sector}

theorem tight_iff :
    v.Tight x ↔ v.south ≤ x ∧ x ≤ v.north ∧ (v.toll x ≤ₐ[H.res G.v] 0) := by
  unfold Band.Tight toll
  apply and_congr_right; intro; apply and_congr_right; intro
  constructor <;> intro h <;> rtrop only [v.fine, h,v.sl_nn x]

theorem tight_south : v.Tight v.south := ⟨le_rfl,v.ord,v.sl_south⟩
theorem tight_north : v.Tight v.north := ⟨v.ord,le_rfl,v.sl_north⟩

theorem toll_tight (h : v.Tight x) : v.toll x ≤ₐ[H.res G.v] 0 :=
  (v.tight_iff.mp h).2.2

theorem tight_inf (h : v.Tight x) (k : v.Tight y) : v.Tight (x ⊓ y) :=
  v.tight_iff.mpr ⟨le_inf h.1 k.1, inf_le_left.trans h.2.1, by
    trop only [v.toll_comp x y,v.toll_nonneg (x ⊔ y),v.toll_tight h,v.toll_tight k]⟩

theorem tight_sup (h : v.Tight x) (k : v.Tight y) : v.Tight (x ⊔ y) :=
  v.tight_iff.mpr ⟨h.1.trans le_sup_left, sup_le h.2.1 k.2.1, by
    trop only [v.toll_comp x y,v.toll_nonneg (x ⊓ y),v.toll_tight h,v.toll_tight k]⟩

theorem pass_mono (h : v.Tight x) (k : v.Tight y) (l : x ≤ y) :
    v.pass x ≤ v.pass y :=
  inf_eq_left.mp (by rw [←v.pass_inf h k, inf_eq_left.mpr l])

theorem lift_one (a : O.Sub) : ∃ x, v.Tight x ∧ v.pass x = a := by
  obtain ⟨x,_,t,e⟩ := v.onto (y := fun _ : fixed Unit => a) (by legal)
  let i : (fixed Unit) := ★(())
  exact ⟨_,t i,e i⟩

@[simp] theorem pass_south : v.pass v.south = ⊥ := by
  obtain ⟨x,t,e⟩ := v.lift_one ⊥
  exact bot_unique ((v.pass_mono v.tight_south t t.1).trans_eq e)
@[simp] theorem pass_north : v.pass v.north = ⊤ := by
  obtain ⟨x,t,e⟩ := v.lift_one ⊤
  exact top_unique (e.symm.trans_le (v.pass_mono t v.tight_north t.2.1))

def send (x) (_ : v.Tight x) := v.pass x

@[legal] theorem legal_send : Legal v.send := by
  legal_intro I x hx k hk
  have hi : HFinite I := Testable.finite
  have : Testable (HFin (hcard I)) := by
    rw [testable_iff_card, hcard_hFin]
    exact testable_card _
  obtain ⟨f,g,h⟩ : ∃ (f : HFin (hcard I) ⟶ᵢ I) (g : I ⟶ᵢ HFin (hcard I)),
      ∀ i, f (g i) = i := by
    generalize (I : NSA.Obj) = J at hi ⊢
    standardize with hi
    let := Fintype.ofFinite J
    rw [Nat.card_eq_fintype_card]
    exact ⟨_,_,(Fintype.equivFin J).left_inv⟩
  have lx := hx.asLegal
  let y j := v.pass (x (f j))
  have ly : Legal y := v.pass_legal (x := fun j => x (f j)) (by legal) (fun _ => k _)
  apply plot_iff_legal.mpr
  simpa only [send,y,h] using (show Legal (fun i => y (g i)) by legal)

-- Keep uniform Small hypotheses
set_option linter.unusedSectionVars false
open IPred
variable {I : NSA.Obj.{0}} [G.Small I] [H.Small I]
variable {z : I → V.Sector}

open Classical in
def partials (z : I → V.Sector) (p : IPred I) :=
  v.south ⊔ Sector.join (fun i => if i ∈ p then z i else ⊥)
@[legal] theorem legal_partials : Legal (@partials G H D κ C κ₂ E V O v) := by
  unfold partials; legal

variable (lz : Legal z)
include lz

private theorem partials_le {p : IPred I} :
    v.partials z p ≤ x ↔ v.south ≤ x ∧ ∀ i ∈ p, z i ≤ x := by
  rw [partials,sup_le_iff,Sector.join_le_iff]
  apply and_congr_right
  intro
  exact forall_congr' (fun i => by by_cases h : i ∈ p <;> simp [h])

private theorem partials_plus (i) (p : IPred I) :
    v.partials z (plus i p) = v.partials z p ⊔ z i := by
  apply eq_of_forall_ge_iff
  simp [v.partials_le lz,or_imp,forall_and]
  tauto

private theorem partials_empty :
    v.partials z emptyP = v.south := by
  apply eq_of_forall_ge_iff; simp [v.partials_le lz]

variable (tz : ∀ i, v.Tight (z i))
include tz

private theorem partials_full [Nonempty I] : v.partials z fullP = Sector.join z := by
  apply eq_of_forall_ge_iff; intro w
  simp [v.partials_le lz,Sector.join_le_iff lz]
  exact fun h => (tz _).1.trans (h (Classical.arbitrary _))

variable [Nonempty I]
theorem tight_join : v.Tight (Sector.join z) := by
  have k (x : V.Sector) (i) : (v.toll (x ⊔ z i)).val ≤ₐ[G.v] (v.toll x).val := by
    rtrop only [v.fine,v.toll_comp x (z i),v.toll_tight (tz i),v.toll_nonneg (x ⊓ z i)]
  have e := ipred_telescope_thru v.fine (fun p => v.toll (v.partials z p))
    (fun p i _ => by rw [v.partials_plus lz]; exact k _ _)
  rw [v.partials_empty lz,v.partials_full lz tz] at e
  let i := Classical.arbitrary I
  exact v.tight_iff.mpr ⟨(tz i).1.trans (Sector.le_join _ _),
    Sector.join_le (fun j => (tz j).2.1),
    by rtrop only [v.fine,e,v.toll_tight v.tight_south]⟩

theorem pass_join_le {w : O.Sub} (h : ∀ i, v.pass (z i) ≤ w) :
    v.pass (Sector.join z) ≤ w := by
  have t (p) : v.Tight (v.partials z p) := by
    classical
    let y i := if i ∈ p then z i else v.south
    have ly : Legal y := by unfold y; legal
    have ty i : v.Tight (y i) := by unfold y; split; exact tz i; exact v.tight_south
    have : v.partials z p = v.south ⊔ Sector.join y := by
      apply eq_of_forall_ge_iff; intro x
      rw [v.partials_le lz,sup_le_iff,Sector.join_le_iff]
      exact and_congr_right fun l => forall_congr' fun i => by
        by_cases a : i ∈ p <;> simp [y,a,l]
    rw [this]
    exact v.tight_sup v.tight_south (v.tight_join ly ty)
  have leg : Legal (fun p => (v.pass (v.partials z p)).leak w) := by
    change Legal (fun p => (v.send _ (t p)).leak w)
    legal
  have e := ipred_telescope (fun p => (v.pass (v.partials z p)).leak w)
    (fun p i _ => by
      rw [v.partials_plus lz, v.pass_sup (t p) (tz i), Sub.sup_leak,
        Sub.leak_eq_zero.mpr (h i), sup_eq_right.mpr (h i), add_zero]) leg
  rw [v.partials_full lz tz,v.partials_empty lz,v.pass_south,Sub.bot_leak] at e
  exact Sub.leak_eq_zero.mp (le_antisymm e (Sub.leak_nonneg ..))

end OAI.NumberTheory.RankCircuits.XTR.Vertical
