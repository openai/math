module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticClose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Increase

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Atlantic

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}


open Wide Laurent

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}


variable [T.AllObj] [T.AllMap]
    {t : Finset V}

section Increase
variable (A)
abbrev gainSlices (t : Finset V) (a b : Pole V) (v : t) : RCat T .L :=
  (RCat.core T .L).obj ((A.band v).B (-b v) (-a v))

abbrev gains (t : Finset V) (a b : Pole V) : RCat T .L :=
  RCat.sigma (A.gainSlices t a b)

variable (hs : o ∈ s) (e : Increase s t a b)

def readGains : A.Γ s b hs ⟶ A.gains t a b :=
  RCat.σlift fun v => A.read s b hs (e.closed v) (-a v) le_rfl

@[reassoc (attr := simp)] lemma readGains_σπ (v : t) :
    A.readGains hs e ≫ RCat.σπ _ v = A.read s b hs (e.closed v) (-a v) le_rfl :=
  RCat.lift_σπ ..

def increaseΓSES :
    Splitting (A.enlarge hs e.enlarge) (A.readGains hs e) :=
  let M := A.model s a hs
  let N := A.model s b hs
  (M.increaseΓSES N A.frame e).liftLiteral
    ((A.tame_model s a hs).increaseΓSES (A.tame_model s b hs)
      A.tame (.const ..) (fun _ => e)).both
    (M.increaseΓSES_r_fringe N A.frame e).drop
    (M.increaseΓSES_s_fringe N A.frame e).drop rfl rfl

instance : Epi (A.readGains hs e) :=
  (A.increaseΓSES hs e).ses.epi

def gainsIn : A.gains t a b ⟶ A.Y s a hs :=
  (A.increaseΓSES hs e).s ≫ A.incl s b hs ≫ A.proj s a hs

@[reassoc] lemma read_gainsIn :
    A.readGains hs e ≫ A.gainsIn hs e = A.incl s b hs ≫ A.proj s a hs :=
  byLiteral ((A.model s a hs).read_gainsIn (A.model s b hs) A.frame e)

omit [T.AllObj] [T.AllMap] in
@[reassoc] lemma id_actY [T.AllObj] [T.AllMap] (hs : o ∈ s) :
    Hom.actY (𝟙 A) s a b hs = A.sec s a hs ≫ A.proj s b hs := by
  simp [Hom.actY]

def increaseYSES :
    Splitting (A.gainsIn hs e) (A.sec s a hs ≫ A.proj s b hs) :=
  let M := A.model s a hs
  let N := A.model s b hs
  (M.increaseYSES N A.frame e).liftLiteral
    ((A.tame_model s a hs).increaseYSES (A.tame_model s b hs)
      A.tame (.const ..) (fun _ => e)).both
    (M.increaseYSES_r_fringe N A.frame e).drop
    (M.increaseYSES_s_fringe N A.frame e).drop rfl rfl

instance : Mono (A.gainsIn hs e) := (A.increaseYSES hs e).ses.mono

def increaseΓSingle (v : t) (hv : ∀ w, w = v) :
    Splitting (A.enlarge hs e.enlarge) (A.read s b hs (e.closed v) (-a v) le_rfl) :=
  (A.increaseΓSES hs e).changeTarget (RCat.sigmaSingle _ v hv)
    (A.readGains_σπ hs e v).symm

@[reassoc] lemma short_read {v} (hv : v ∉ s) {k l} (hk : k ≤ -a v)
    (hl : l ≤ -a v) :
    A.read s a hs hv l hk = 0 :=
  byLiteral ((A.model s a hs).short_read hv hk hl)

lemma exists_factor_increase {W : RCat T .L} (f : W ⟶ A.Γ s b hs)
    (hf : ∀ v : t, f ≫ A.read s b hs (e.closed v) (-a v) le_rfl = 0) :
    ∃ g, g ≫ A.enlarge hs e.enlarge = f := by
  refine ⟨f ≫ (A.increaseΓSES hs e).r, ?_⟩
  rw [Category.assoc,(A.increaseΓSES hs e).factor_i]
  exact RCat.σπ_ext (by simpa using hf)

end Increase
namespace Hom

/-!
## Descending the action

An Atlantic arrow specifies that for sufficiently large sets of open
places (and no poles allowed elsewhere) it preserves meromorphic
sections. Descend to any smaller set and pole bounds compatible at
closed places, using the SES above.

The pole bounds need not be integral. We first close with loose
integral bounds (using finite-band compatibility and expansion rows
at the new places), then tighten (using the read formulas and exact
allowances on the finite bands).
-/

variable {f : A ⟶ B} (hs : o ∈ s)

lemma loose (f : A ⟶ B) (a b : Pole V) (v : V) :
    ∃ j : ℤ, (j:ℝ) ≤ -b v ∧
      (v ∉ s → A.exp s a hs v ≫ f.localMap v ≫ (B.LA v).proj ((B.LA v).lt j) = 0) := by
  by_cases hv : v ∈ s
  · exact ⟨_,Int.floor_le _,by simp [hv]⟩
  have e := (ne_of_mem_of_not_mem hs hv).symm
  obtain ⟨i,hi⟩ := exists_int_le (-a v)
  obtain ⟨r,hr⟩ := (f.finiteMap v e).low i
  obtain ⟨j,hj⟩ := exists_int_le (min r (-b v))
  obtain ⟨h,g⟩ := le_min_iff.mp hj
  refine ⟨j,g,fun _ => ?_⟩
  rw [← Category.assoc]
  apply RCat.hom_ext'
  intro y x
  rw [RCat.comp_proj_apply]
  exact ((A.exp_allows s a hs hv hi _).comp
    ((f.finite_allows e).mp (hr.mono le_rfl h))).eq_zero le_rfl y.2

lemma tighten {v} (hv : v ∉ s) {d : A.Γ s a hs ⟶ B.Γ s c hs}
    (e : d ≫ B.exp s c hs v = A.exp s a hs v ≫ f.localMap v)
    (hf : f.AllowsOff s a b) (h : b v ≤ c v) :
    d ≫ B.read s c hs hv (-b v) le_rfl = 0 := by
  have q := hf.get hs hv
  rw [read_of_exp hs hs hv hv _ e le_rfl le_rfl (q.mono le_rfl (neg_le_neg h)) q,
    A.short_read hs hv le_rfl le_rfl,Limits.zero_comp]

lemma close_descend (hf : f.AllowsOff s a b)
    (sub : s ⊆ t) (he : ∀ v ∉ t, b v = c v)
    (d : A.Γ s a hs ⟶ B.Γ t c (sub hs))
    (hd : ∀ v ∈ t,
      d ≫ B.exp t c (sub hs) v = A.exp s a hs v ≫ f.localMap v) :
    ∃ g : A.Γ s a hs ⟶ B.Γ s b hs, ∀ v ∈ t,
      g ≫ B.exp s b hs v = A.exp s a hs v ≫ f.localMap v := by
  classical
  choose k hk h using loose hs f a b
  let p := patch t b (fun v => -(k v:ℝ))
  have closing : Closing s t p c k :=
    ⟨sub,fun v e => (patch_notMem _ _ _ e).trans (he v e),
      fun v => by rw [patch_mem _ _ _ v.mem,neg_neg]⟩
  obtain ⟨g,e⟩ := B.exists_factor_enlarge hs closing d (fun v => by
    rw [← Category.assoc,hd _ v.mem,Category.assoc]
    exact h _ v.notMem)
  have hg (v : V) (hv : v ∈ t) :
      g ≫ B.exp s p hs v = A.exp s a hs v ≫ f.localMap v := by
    rw [← hd v hv, ← e, Category.assoc,B.enlarge_exp]
  have inc : Increase s (t \ s) b p := by
    refine ⟨fun v => (Finset.mem_sdiff.mp v.2).2,?_,?_⟩
    · intro v _
      by_cases hv : v ∈ t
      · rw [patch_mem _ _ _ hv]
        exact le_neg.mpr (hk v)
      · rw [patch_notMem _ _ _ hv]
    · intro v out miss
      exact (patch_notMem _ _ _ (fun hv => miss (Finset.mem_sdiff.mpr ⟨hv,out⟩))).symm
  obtain ⟨g',e'⟩ := B.exists_factor_increase hs inc g (fun v =>
    tighten hs (inc.closed v) (hg v (Finset.mem_sdiff.mp v.2).1) hf (inc.le (inc.closed v)))
  exact ⟨g',fun v hv => by rw [← hg v hv, ← e', Category.assoc, B.enlarge_exp]⟩

lemma descended_exp (hf : f.AllowsOff s a b) (v : V) :
    f.actΓ s a b hs ≫ B.exp s b hs v = A.exp s a hs v ≫ f.localMap v := by
  obtain ⟨t,large,sub,ta,tb,tv⟩ := (f.large.and
    ((eventually_ge_atTop s).and
      ((eventually_ge_atTop a.support).and
        ((eventually_ge_atTop b.support).and (eventually_ge_atTop {v}))))).exists
  have x : Enlargement s t a 0 :=
    ⟨sub,fun w h => (Finsupp.notMem_support_iff.mp (fun y => h (ta y))).le⟩
  have y : ∀ w ∉ t, b w = (0 : Pole V) w :=
    fun w h => Finsupp.notMem_support_iff.mp (fun z => h (tb z))
  obtain ⟨g,hg⟩ := close_descend hs hf sub y
    (A.enlarge hs x ≫ f.actΓ t 0 0 (sub hs)) (fun w h => by
      rw [Category.assoc,actΓ_exp_of _ (large _) ⟨w,h⟩,A.enlarge_exp_assoc])
  have eq : g ≫ B.incl s b hs = A.incl s a hs ≫ f.locals s :=
    RCat.σπ_ext fun w => by
      rw [Category.assoc,Category.assoc, incl_σπ, locals_σπ, incl_σπ_assoc, hg w (sub w.2)]
  rw [actΓ, ← Category.assoc (A.incl ..), ← eq,Category.assoc g,B.incl_ret,
    Category.comp_id,hg v (tv (by simp))]

end Hom
end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
