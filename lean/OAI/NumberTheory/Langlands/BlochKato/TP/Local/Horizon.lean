module
public import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ensemble
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Slides

/-!
# Linearity of section lengths from slide units
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric
namespace Local


section
variable (hs : 0 ≤ s) (le : s ≤ t) (d : D)
include hs le

omit [IsOrderedAddMonoid D] in
theorem back_den :
    F.den {e (t-s)} (d-e s) = F.den {e t} d := by
  rw [F.den_singleton (map_nonneg _ (sub_nonneg.mpr le)),
      F.den_singleton (map_nonneg _ (hs.trans le)),map_sub,sub_sub,add_sub_cancel]

theorem backTo : F.To {e (t-s)} (d-e s) {e t} d :=
  ⟨F.mono (sub_le_self d (map_nonneg _ hs)), (back_den F e hs le d).le⟩

theorem short_back :
    DC.Short (backTo F e hs le d).map (F.winShort e d hs le) := by
  apply Short.ofSES
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,fun y => ⟨?_,?_⟩,(F.winShortTo e d hs le).same_surj⟩
  · intro x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [To.map_rf,rf_zero,rf_zero,back_den F e hs le]
    exact id
  · obtain ⟨y,rfl⟩ := F.rf_surj _ _ y
    rw [winShort,To.map_rf,rf_zero,den_singleton _ (map_nonneg _ hs)]
    intro hy
    exact ⟨(F.rf {e (t-s)} (d-e s)).f ⟨y.val,hy⟩, (backTo F e hs le d).map_rf _⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [To.map_rf,winShort,To.map_rf,rf_zero,den_singleton _ (map_nonneg _ hs)]
    exact x.2

end

structure Horizon (good : D → Prop) : Prop where
  shift {d : D} : good d → ∀ s, good (d + e s)
  solid {d : D} : good d → ∀ t, 0 ≤ t → E.SolidRank (sheet F {e t} d)
  van {d : D} : good d → ∀ t, 0 ≤ t → (F.slot {e t} d).Van 1

def spanLen (d : D) (t : ℝ) : ℝ := (E.length (sheet F {e t} d)).toReal

def spanChart (d : D) (a b : ℝ) := spanLen F e (d+e b) (b-a)

namespace Horizon
variable {F e} {good : D → Prop}
variable (h : Horizon F e good)
include h

omit [IsOrderedAddMonoid D] in
theorem retreat (hd : good d) (s : ℝ) : good (d-e s) := by
  rw [sub_eq_add_neg, ← map_neg]
  exact h.shift hd _

theorem ses (hd : good d) (hs : 0 ≤ s) (le : s ≤ t) :
    SES ((backTo F e hs le d).map.cycles 0) ((F.winShort e d hs le).cycles 0) :=
  (short_back ..).ses_cycles _ (h.van (h.retreat hd s) _ (sub_nonneg.mpr le))

theorem rk_short (hd : good d) (hs : 0 ≤ s) (le : s ≤ t) :
    E.rk ((F.winShort e d hs le).cycles 0) = spanLen F e d s :=
  E.rk_of_surjective _ (h.ses hd hs le).surj

theorem span_add (hd : good d) (hs : 0 ≤ s) (le : s ≤ t) :
    spanLen F e d t = spanLen F e (d-e s) (t-s) + spanLen F e d s := by
  have ses := h.ses hd hs le
  unfold spanLen
  rw [E.length_exact _ _ ses.inj (Submodule.ext (fun x => (ses.ex x).symm)) ses.surj,
    ENNReal.toReal_add (h.solid (h.retreat hd s) _ (sub_nonneg.mpr le)).finite
      (h.solid hd _ hs).finite]

theorem chart_add (hd : good d) {x y z : ℝ} (i : x ≤ y) (j : y ≤ z) :
    spanChart F e d x y + spanChart F e d y z = spanChart F e d x z := by
  unfold spanChart
  rw [h.span_add (h.shift hd z) (sub_nonneg.mpr j) (sub_le_sub le_rfl i),map_sub,
      add_sub_assoc,sub_sub_cancel,sub_sub_eq_add_sub]
  congr 2
  abel

theorem rk_raise (hd : good d) (hs : 0 ≤ s) (le : s ≤ t) :
    E.rk ((raise F e {e t} d (sub_nonneg.mpr le)).cycles 0) = spanLen F e d s := by
  rw [← h.rk_short hd hs le]
  apply E.rk_eq_of_ker
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,
    ← dusk_raise (hs.trans le), ← dusk_short (hs.trans le),sub_sub_cancel]

end Horizon

theorem Globe.Works.split_slide {G : Globe} (w : G.Works) (U : Spot p) {x y : ℝ} (pos : 0 < x+y) :
    ∃ r s : G.S, G.near U r x ∧ G.near U s y ∧ s*r = 1 := by
  obtain ⟨u,r,s⟩ := w.slide U ((y-x)/2) (half_pos pos)
  exact ⟨u,↑(u⁻¹),r.mono (by linarith),s.mono (by linarith),u.inv_mul⟩

namespace Horizon

variable {F} {good : D → Prop} {U : Spot p} {n : Pin →+o D} {G : Globe}
variable (h : Horizon F (U.stepper n) good)
    (A : Act G F n) (cl : Clear F n) (w : G.Works)
include h A cl w

theorem span_le (hd : good d) (hs : 0 ≤ s) (lt : s < t) (z : ℝ) :
    spanLen F (U.stepper n) d s ≤ spanLen F (U.stepper n) (d+U.stepper n z) t := by
  let e := U.stepper n
  have ht := hs.trans lt.le
  have nn := sub_nonneg.mpr lt.le
  obtain ⟨x,y,hx,hy,eq⟩ := w.split_slide U (show 0 < z+(t-s-z) by linarith)
  have i : d+e z + e (t-s-z) ≤ d+e (t-s) := by
    rw [add_assoc, ← map_add, add_sub_cancel]
  have j : d+e 0 ≤ d+e (t-s) := add_le_add le_rfl (e.monotone' nn)
  let k := Focus.win (F:=F) (n:=n) U ht

  let f := A.drift cl k hx (le_refl (d+e z))
  let g := A.drift cl k hy i
  have comp : g.comp f = raise F e _ d nn := by
    rw [A.drift_comp cl k hx hy (G.near_one U) eq _ i j, raise,
      A.drift_one cl k _ j (le_add_of_nonneg_right (map_nonneg _ nn))]
  have fin := (h.solid (h.shift hd z) t ht).finite
  rw [← h.rk_raise hd hs lt.le, ← comp]
  exact (E.rk_comp_le_left (g.cycles 0) (f.cycles 0) fin).trans (E.rk_le_source _ fin)

theorem chart_le (hd : good d) {x y z v : ℝ} (i : x ≤ y) (lt : y-x < v-z) :
    spanChart F (U.stepper n) d x y ≤ spanChart F (U.stepper n) d z v := by
  have cmp := h.span_le A cl w (h.shift hd y) (sub_nonneg.mpr i) lt (v-y)
  rw [add_assoc, ← map_add, add_sub_cancel] at cmp
  exact cmp

theorem slides (hd : good d) : Slides (spanChart F (U.stepper n) d) where
  nonneg _ := ENNReal.toReal_nonneg
  add := h.chart_add hd
  shift i _ lt := h.chart_le A cl w hd i lt
  back i _ lt := h.chart_le A cl w hd i lt

theorem linear (hd : good d) (ht : 0 ≤ t) :
    spanLen F (U.stepper n) d t = t * spanChart F (U.stepper n) d 0 1 := by
  simpa only [spanChart,map_zero,add_zero,zero_sub,neg_neg] using
    (h.slides A cl w hd).linear (neg_nonpos.mpr ht)

end Horizon

open Point
variable {X : Type} [AddCommGroup X] [Module E.R X]

/-- Linearly filtered sheet. -/
structure Stretch (t : ℝ) (deep : ℝ → Submodule E.R X) : Prop extends E.SolidRank X where
  nonneg : 0 ≤ t
  all : deep 0 = ⊤
  zero : deep t = ⊥
  anti : Antitone deep
  compact (s : ℝ) : E.Compact (deep s : Set X)
  slope : ∃ c : ℝ, 0 ≤ c ∧ ∀ s, 0 ≤ s → s ≤ t →
    (E.length (deep s)).toReal = (t-s)*c

theorem Horizon.stretch {F : Fabric E.R D} {good : D → Prop}
    {U : Spot p} {n : Pin →+o D} {G : Globe}
    (h : Horizon F (U.stepper n) good)
    (A : Act G F n) (cl : Clear F n) (w : G.Works)
    (hd : good d) (ht : 0 ≤ t) :
    Stretch t (dusk F (U.stepper n) ht d) where
  toSolidRank := h.solid hd _ ht
  nonneg := ht
  all := dusk_all ht le_rfl
  zero := dusk_zero ht le_rfl
  anti := dusk_anti ht
  compact := dusk_compact ht (fun t i => (h.solid hd t i).stone)
  slope := by
    let e := U.stepper n
    refine ⟨spanChart F e d 0 1, ENNReal.toReal_nonneg, fun s hs le => ?_⟩
    have k := E.rk_add_length_ker ((F.winShort e d hs le).cycles 0) (h.solid hd t ht).finite

    rw [dusk_ker ht hs le (by rw [max_eq_left hs,min_eq_left le]), sub_mul,
      ← h.linear A cl w hd hs, ← h.linear A cl w hd ht, eq_sub_iff_add_eq',
      ← h.rk_short hd hs le]
    exact k

namespace Stretch

variable {deep : ℝ → Submodule E.R X} (h : Stretch t deep)
include h

theorem all_of (hs : s ≤ 0) : deep s = ⊤ :=
  top_unique (h.all ▸ h.anti hs)

theorem zero_of (hs : t ≤ s) : deep s = ⊥ :=
  bot_unique (h.zero ▸ h.anti hs)

theorem full_bound :
    ∃ c : ℝ, 0 ≤ c ∧ (E.length X).toReal = t*c ∧ ∀ s, s ≤ t →
      (E.length (deep s)).toReal ≤ (t-s)*c ∧
      (0 ≤ s → (E.length (deep s)).toReal = (t-s)*c) := by
  obtain ⟨c,hc,lin⟩ := h.slope
  have tot := lin 0 le_rfl h.nonneg
  rw [sub_zero,h.all,Point.length_top] at tot
  refine ⟨c,hc,tot,fun s le => ⟨?_,fun hs => lin s hs le⟩⟩
  rcases le_total 0 s with i|i
  · exact (lin s i le).le
  · rw [h.all_of i,Point.length_top,tot]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (add_le_of_nonpos_right i)) hc

omit h in
private theorem erase {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε*c) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε he
  rcases hc.eq_or_lt with hc|hc
  · subst c
    exact le_trans (h ε he) (by rw [mul_zero]; linarith)
  · simpa only [div_mul_cancel₀ ε hc.ne'] using h (ε/c) (div_pos he hc)

theorem finite_sub (M : Submodule E.R X) : E.length M ≠ ⊤ :=
  ne_top_of_le_ne_top h.finite (E.length_submodule_le _)

theorem mono {M N : Submodule E.R X} (le : M ≤ N) :
    (E.length M).toReal ≤ (E.length N).toReal :=
  ENNReal.toReal_mono (h.finite_sub _) (E.length_mono le)

theorem reflect {M N : Submodule E.R X} (cm : E.Compact (M : Set X)) (le : M ≤ N)
    (cmp : (E.length N).toReal ≤ (E.length M).toReal) : M = N :=
  h.stone.eq_of_length_le cm (h.finite_sub _) le
    ((ENNReal.toReal_le_toReal (h.finite_sub _) (h.finite_sub _)).mp cmp)

theorem freeze {x : X} (hx : ∀ ε : ℝ, 0 < ε → x ∈ deep (s-ε)) : x ∈ deep s := by
  rcases le_total s 0 with hs|hs
  · rw [h.all_of hs]; trivial
  rcases lt_or_ge t s with i|i
  · have q := hx (s-t) (sub_pos.mpr i)
    rwa [sub_sub_cancel,h.zero, ← h.zero_of i.le] at q
  let M := ⨅ ε : ℝ, ⨅ _ : 0 < ε, deep (s-ε)
  have le : deep s ≤ M := le_iInf₂ fun _ he => h.anti (sub_le_self _ he.le)
  have xm : x ∈ M := by simp only [M, Submodule.mem_iInf]; exact hx
  suffices deep s = M by rwa [this]
  apply h.reflect (h.compact _) le
  obtain ⟨c,hc,_,lin⟩ := h.full_bound
  rw [(lin s i).2 hs]
  apply erase hc
  intro ε he
  apply (h.mono (iInf₂_le ε he : M ≤ deep (s-ε))).trans
  rw [← add_mul, show t-s+ε = t-(s-ε) by abel]
  exact (lin _ ((sub_le_self s he.le).trans i)).1

/-- If we have arbitrarily accurate shifts by `s` feeding into M,
the length bound puts the entire tail in M. -/
theorem fill (hs : 0 ≤ s) (le : s ≤ t)
    {M : Submodule E.R X} (cm : E.Compact (M : Set X))
    (hyp : ∀ ε : ℝ, 0 < ε → ∃ f : Module.End E.R X, f.range ≤ M ∧
      f.range ≤ deep s ∧ f.ker ≤ deep (t-(s+ε))) :
    deep s ≤ M := by
  suffices deep s ⊓ M = deep s by rw [← this]; exact inf_le_right
  apply h.reflect (h.stone.inter (h.compact s) cm) inf_le_left
  obtain ⟨c,hc,tot,lin⟩ := h.full_bound
  rw [(lin s le).2 hs]
  apply erase hc
  intro ε he
  obtain ⟨f,m,d,k⟩ := hyp ε he
  apply le_trans _ (add_le_add (h.mono (le_inf d m)) le_rfl)
  have bound := (h.mono k).trans (lin _ (sub_le_self _ (add_nonneg hs he.le))).1
  rw [sub_sub_cancel] at bound
  have len := E.rk_add_length_ker f h.finite
  rw [tot] at len
  change (t-s)*c ≤ E.rk f + _
  linarith only [len,bound]
