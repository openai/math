module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Lane

/-!
# Aperture domain

`Setup` describes the domain where we run the aperture calculation. Demand
the pair tests on a larger domain to cover single-lane operation at age
the sum of two ages. Full-width and thin variants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {F : GField}

structure Setup (C : Cellar F) (v : FinPlace F) where
  ok : Profile F.G → Prop
  big : Profile F.G → Prop
  down {f g} : f ≤ g → ok g → ok f
  enlarge {f} : ok f → big f
  big_fit {f} : big f → f.mass ≤ C.w
  apex : PairApex C.r (logPrime v.p) (coeff v) big C.m
  thicken {S : Subgroup F.G} {p q : Lane v} {x y a b u : ℝ} {f : Profile F.G}
      (hxy : x < y) (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 ≤ u) (hu' : u ≤ a+b)
      (hw : ok (f + p.band S x y a + q.band S x y b)) :
    big (f + q.band S x y u)

namespace Setup

variable {C : Cellar F} {v : FinPlace F} (R : Setup C v)

lemma fit {f} (h : R.ok f) : f.mass ≤ C.w := R.big_fit (R.enlarge h)


section

variable {S : Subgroup F.G} {p q : Lane v} {f : Profile F.G}
  {x y a b u : ℝ}

lemma thicken_mass (hxy : x < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hu' : u ≤ a+b) :
    (f + q.band S x y u).mass ≤ (f + p.band S x y a + q.band S x y b).mass := by
  simp only [Profile.mass_add, Lane.mass_band _ _ hxy.le ha,
    Lane.mass_band _ _ hxy.le hb, Lane.mass_band _ _ hxy.le hu]
  rw [add_assoc, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu'
    (mul_nonneg (sub_nonneg.mpr hxy.le) (Lane.share_pos S).le))

def full (ha : PairApex C.r (logPrime v.p) (coeff v) (Fits C.w) C.m) :
    Setup C v where
  ok := Fits C.w
  big := Fits C.w
  down _h hw := (Profile.mass_le_mass _h).trans hw
  enlarge := id
  big_fit := id
  apex := ha
  thicken hxy ha hb hu hu' hw := (thicken_mass hxy ha hb.le hu hu').trans hw

end

end Setup

lemma FitsThin.mono {w x d m m' : ℝ} {f g : Profile F.G}
    (h : FitsThin w x d m f) (hg : g ≤ f) (hm : m ≤ m') : FitsThin w x d m' g :=
  ⟨(Profile.mass_le_mass hg).trans_lt h.1, fun z =>
    ⟨(hg z).trans ((h.2 z).1.trans hm),fun hz =>
      (h.2 z).2 ((lt_of_le_of_ne' (g.nonneg z) hz).trans_le (hg z)).ne'⟩⟩

namespace Setup

variable {C : Cellar F} {v : FinPlace F} (R : Setup C v)

def thin {x₀ D M : ℝ} (hM : 0 < M)
    (ha : PairApex C.r (logPrime v.p) (coeff v) (FitsThin C.w x₀ D M) C.m) :
    Setup C v where
  ok := FitsThin C.w x₀ D (M/4)
  big := FitsThin C.w x₀ D M
  down h hw := hw.mono h le_rfl
  enlarge hw := hw.mono le_rfl (by linarith)
  big_fit hw := hw.1.le
  apex := ha
  thicken {S p q x y a b u f} hxy ha hb hu hu' hw := by
    refine ⟨(thicken_mass hxy ha hb.le hu hu').trans_lt hw.1, fun z => ?_⟩
    obtain ⟨hm,hs⟩ := hw.2 z
    have hfa : a ≤ M / 4 := by
      have := (hw.2 (p.point y)).1
      rw [Profile.add_apply,Profile.add_apply,Lane.band_point _ _ ⟨hxy,le_rfl⟩ ha] at this
      linarith only [this,f.nonneg_apply (p.point y),(q.band S x y b).nonneg_apply (p.point y)]
    have hp := (p.band S x y a).nonneg_apply z
    simp only [Profile.add_apply, Lane.band_apply S q,
      max_eq_left hb.le,max_eq_left hu] at hm hs ⊢
    have hz := f.nonneg_apply z
    split_ifs at hm hs ⊢
    · exact ⟨by linarith,fun _ => hs (by linarith)⟩
    · rw [add_zero] at hm hs ⊢
      exact ⟨by linarith,fun h => hs (by have := hz.lt_of_ne h.symm; linarith)⟩


/-- Further pair tests, also for use with pooled contacts. -/
structure Gate (S : Subgroup F.G) : Prop where
  depth {p q : Lane v} {x y a b : ℝ}
      (hxy : x < y) (hl : y-x ≤ logPrime v.p) (hd : p.Apart S q) (ha : 0 ≤ a) (hb : a ≤ b) :
    MatchTest C.r R.big C.m (p.band S x y a) (q.band S x y b) ((b-a)*p.touch S q x)
  upper {p q : Lane v} {x y a b : ℝ}
      (hxy : x < y) (hl : y-x ≤ logPrime v.p) (hd : p.Apart S q) (ha : 0 ≤ a) (hb : 0 ≤ b)
      {f : Profile F.G} (hf : f.Step) (hw : R.ok (f + p.band S x y a + q.band S x y b))
      {H} (h : 0 ≤ H) :
    C.excess C.sector H f (p.band S x y a) (q.band S x y b) ≤
      C.r * (Lane.share S * a * b) * ((y-x)*p.touch S q y)

lemma base {f g g' : Profile F.G} (hw : R.ok (f + g + g')) :
    f.mass ≤ C.w :=
  R.fit (R.down (le_trans (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le)) hw)

lemma gate_bot : R.Gate ⊥ where
  depth {p q x y a b} hxy hl hd ha hb := by
    have h := R.apex.depth (p.time x) _ p.g q.g (q.j-p.j) a b
      (sub_pos.mpr hxy) hl (by simpa using p.apart_shift ⊥ q hd) ha hb
    rw [p.time_shift] at h
    rwa [Lane.band_bot,Lane.band_bot,Lane.touch,poolCoeff_bot]
  upper {p q x y a b} hxy hl hd ha hb f hf hw H h := by
    have hi := R.apex.aligned (p.time x) _ p.g q.g (q.j-p.j) a b
      (sub_pos.mpr hxy) hl (by simpa using p.apart_shift ⊥ q hd) ha hb
    rw [p.time_shift, ← p.band_bot, ← q.band_bot] at hi
    refine le_trans (C.excess_upper h (R.base hw) (hi f hf (R.enlarge hw) H h)) ?_
    rw [Lane.touch,poolCoeff_bot,Lane.share,Subgroup.card_bot,Nat.cast_one,
      ← p.time_sub x y,add_sub_cancel]
    exact le_of_eq (by ring)


/-- Once the two increments have stabilized the exact aperture value holds. -/
structure Paid (a b : Profile F.G) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  eq {f : Profile F.G} (hf : f.Step) (hw : R.ok (f+a+b)) {H} (h : D ≤ H) (e : C.E) :
    C.excess e H f a b = C.r * overlap v a b

namespace Paid

variable {R} {a a' b : Profile F.G} {D D' : ℝ}

lemma mono (h : R.Paid a b D) (hle : D ≤ D') : R.Paid a b D' :=
  ⟨h.nonneg.trans hle, fun {_} hf hw {_} hk => h.eq hf hw (hle.trans hk)⟩

lemma symm (h : R.Paid a b D) : R.Paid b a D :=
  ⟨h.nonneg, fun {f} hf hw {H} hk e => by
    rw [Cellar.excess_comm, overlap_comm]
    exact h.eq hf (by rwa [add_right_comm]) hk e⟩

lemma zero (R : Setup C v) (b) : R.Paid 0 b 0 :=
  ⟨le_rfl, fun {_} _ _ {_} _ _ => by simp⟩

lemma add_left (h : R.Paid a b D) (h' : R.Paid a' b D') (ha : a.Step) :
    R.Paid (a+a') b (D+D') := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_⟩
  intro f hf hw H hk e
  have hw₁ := R.down (add_le_add (add_le_add le_rfl (le_add_of_nonneg_right bot_le)) le_rfl) hw
  have hw₂ : R.ok (f+a+a'+b) := by rwa [add_assoc f a a']
  have h₁ := (le_add_of_nonneg_right h'.nonneg).trans hk
  have h₂ := (le_add_of_nonneg_left h.nonneg).trans hk
  rw [C.excess_add e h'.nonneg h₂ (R.fit hw), overlap_add_left,
    h.eq hf hw₁ h₁,h'.eq (hf.add ha) hw₂ h₂,mul_add]
  · rw [h.eq hf hw₁ h₁, h.eq hf hw₁ (le_sub_iff_add_le.mpr hk)]
  · rw [h'.eq (hf.add ha) hw₂ h₂, h'.eq (hf.add ha) hw₂ le_rfl]

lemma sum_left {ι : Type*} (s : Finset ι) (c : ι → Profile F.G) (d : ι → ℝ)
    (hc : ∀ i ∈ s, (c i).Step) (h : ∀ i ∈ s, R.Paid (c i) b (d i)) :
    R.Paid (∑ i ∈ s, c i) b (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero R b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hc h
    exact h.1.add_left (ih hc.2 h.2) hc.1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Setup.Paid
