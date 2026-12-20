module
public import OAI.NumberTheory.EllipticRank.Oscillator.Feel
public import OAI.NumberTheory.EllipticRank.Oscillator.Zip
public import OAI.NumberTheory.EllipticRank.Oscillator.Bottle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Glaze
set_option synthInstance.maxSize 4096

variable {z : Station} (p : z.Scope) {I : Type*}

instance (q : Params) : CoeFun q.intGrid (fun _ => q.coords → q.coords → ℤˢ) where
  coe M i j := ★(M i j)

/-- Invariant for both digit tests on the key. -/
def Buttoned (key : z.coords → I) (U : p.tape.Sub) : Prop :=
  ∀ M, p.Affordable M → (∀ i j, M i j ≠ 0 → key i = key j) →
    ∀ b, (p.digit b M).image U ≤ U

abbrev Tight := p.Buttoned fun _ => ()

def pinTests (f : p.tape.End) : Prop :=
  ∃ M b, p.Affordable M ∧ f = p.digit b M

variable {p}

theorem tight_iff {u : p.tape.Sub} :
    p.Tight u ↔ ∀ f, p.pinTests f → f.image u ≤ u := by
  constructor
  · rintro h _ ⟨M,b,a,rfl⟩; exact h M a (fun _ _ _ => rfl) b
  · intro h M a _ b; exact h _ ⟨M,b,a,rfl⟩

theorem tight_restrict {U} (u : z.FineCut U) :
    p.Tight (z.restrict U p.w) := by
  intro M a _ b
  refine Hom.image_le_iff.mpr fun x h => ?_
  have f : p.roll M a x ∈ₕ z.restrict U p.triple :=
    (z.mem_restrict).mpr (by
      rw [p.roll_val]
      exact u.strut M (Zone.act_mem_image _ (z.mem_restrict.mp h)))
  rw [← p.zip u (x := p.double) (by trop), Iso.mem_image, Sub.mem_prod,
    ← p.zip u p.width,Iso.mem_image,Sub.mem_prod] at f
  cases b
  · simpa only [digit,head,dite_eq_left a,first, Hom.comp_apply,Hom.fst_apply] using f.1
  · simpa only [digit,neck,dite_eq_left a,middle, Hom.comp_apply,Hom.fst_apply,Hom.snd_apply] using f.2.1

theorem Buttoned.project {key : z.coords → I} {u}
    (h : p.Buttoned key u)
    {A} (a : p.Focused A)
    (s : ∀ i j, A i j ≠ 0 → key i = key j) :
    (p.project A).image u ≤ u := by
  have b : p.Affordable (p.snap A) :=
    (p.snapcost a).mono (by trop [p.log_bounds])
  have e : p.project A = p.digit true (p.snap A) := by
    rw [Scope.project,dite_eq_left a,digit, neck,dite_eq_left b]; rfl
  rw [e]
  refine h _ b (fun i j n => s i j fun g => n ?_) true
  standardize with g
  simp [trim,g]

theorem table_affordable {A} (h : z.Pass p.w p.double A) :
    p.Affordable (z.table A) := by
  have b := z.scoped_bottled h.ok
  rw [← z.gloss_table h.ok] at b
  refine b.mono ?_
  have v := h.covers
  unfold Params.ht at v
  apply (div_le_div_iff_of_pos_right (by trop : (0 : ℝˢ) < z.n)).mp
  rw [add_div,add_div,mul_div_assoc,pay,mul_div_cancel_left₀ _ (by trop)]
  simp only [add_div]
  trop [z.fits.kit,z.fits.log_dg]

theorem Buttoned.pass {key : z.L → I} {u}
    (h : p.Buttoned (fun i => key (ifst i)) u)
    {A} (a : z.Pass p.w p.double A)
    (s : ∀ i j, A i j ≠ 0 → key i = key j) :
    (z.vx p.w p.double A).image u ≤ (p.wind p.width).image (u.prod u) := by
  have b := table_affordable a
  have d := h _ b (fun i j n => s _ _ fun g => n (by
    have l := z.bottled_off _ _ _ g
    rw [← z.gloss_table a.ok] at l
    standardize with l
    simpa [pushZ] using l))
  refine Hom.image_le_iff.mpr fun x hx => ?_
  rw [Iso.mem_image,Sub.mem_prod]
  generalize e : (p.wind p.width).symm _ = y
  have r := p.wind_val p.width y
  replace e : z.vx _ _ A x = (p.wind p.width) y := by rw [← e]; exact (Iso.apply_symm_apply ..).symm
  rw [← e,z.vx_val a,← z.grid.strut_table a.ok] at r
  obtain ⟨l,k⟩ := digits_of b (x := x) (y := y.fst) (w := y.snd) 0 (by
    simpa [val,raise] using r)
  rw [← l, ← k]
  exact ⟨Hom.image_le_iff.mp (d false) hx,Hom.image_le_iff.mp (d true) hx⟩

end OAI.NumberTheory.RankCircuits.Square.Station.Scope
