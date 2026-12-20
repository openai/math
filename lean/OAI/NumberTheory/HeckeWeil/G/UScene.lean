module
public import OAI.NumberTheory.HeckeWeil.G.Scene
public import OAI.NumberTheory.HeckeWeil.G.GaussLaw
public import OAI.NumberTheory.HeckeWeil.G.UStage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Ultralimits of scenes and arrows -/

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open OAI.NumberTheory.HeckeWeil.AR Filter Topology
open Scene

namespace Ultra

variable {ι : Type 1} {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable (U : Ultrafilter ι) (T : ι → Scene ν F)

def flips : Flips (into U (fun i => (T i).r)) where
  gate n A := total U fun i => (T i).f.gate n A
  sq n A := by
    rw [seq_total, id_total]
    exact total_eq.mpr (.of_forall fun i => (T i).f.sq n A)
  natural n _ _ g := by
    simp only [into, seq_total]
    exact total_eq.mpr (.of_forall fun i => (T i).f.natural n g)
  zip n A B := by
    simp only [into, par_total, seq_total]
    exact total_eq.mpr (.of_forall fun i => (T i).f.zip n A B)

variable [Free U] [ResetAPI]

/-- Ultralimit scene. -/
@[implicit_reducible] def scene : Scene ν F where
  st := stage U (fun i => (T i).st)
  r := into U (fun i => (T i).r)
  f := flips U T

lemma scene_part (n A B) :
    (scene U T).f.part n A B = total U (fun i => (T i).f.part n A B) := by
  change (flips U T).part n A B = _
  simp only [Flips.part, flips, into, id_total, inv_total, par_total, seq_total]

variable {U T}

section normal

variable {R : ι → Stage ν} {A : (stage U R).F} {x : ∀ i, (R i).X (A i)}

lemma exists_normal [StrikeAPI] [DisplAPI.{1}] {σ : ℝ}
    (hs : Tendsto (fun i => size (x i)) U (𝓝 σ))
    (hc : ∀ t, Tendsto (fun i => call 0 (x i) t) U (𝓝 (strike (gauss σ) t))) :
    ∃ a : (stage U R).X A, Lim x a.val ∧ Normal a := by
  have hn : Near U x 0 := ⟨_, hs.eventually_le_const (lt_add_one σ)⟩
  let b : web U (fun i => (R i).X) A := hn.pt
  have hb : Lim x b := hn.lim_pt
  have k : Normal b := by
    rw [normal_iff, tendsto_nhds_unique hb.size hs]
    exact fun t => tendsto_nhds_unique (lim_zero.call hb tendsto_const_nhds) (hc t)
  exact ⟨⟨b, k.tight⟩, hb, k⟩

lemma exists_normal_of_normal [StrikeAPI] [DisplAPI.{1}]
    (hs : Near U x 0) (h : ∀ᶠ i in U, Normal (x i)) :
    ∃ a : (stage U R).X A, Lim x a.val ∧ Normal a :=
  exists_normal hs.lim_pt.size fun t =>
    (((continuous_strike_gauss t).tendsto _).comp hs.lim_pt.size).congr'
      (h.mono fun _ hi => (hi t).symm)

end normal

variable {S : Scene ν F} (p : G.Patch U)
  (a : ∀ i, p i → Arrow S (T i))

open Classical in
def aGen (x : S.st.X (S.r A)) (i : ι) : (T i).st.X ((T i).r A) :=
  if h : p i then (a i h).gen.pt x else 0

open Classical in
def aLoc (v : P) (y : S.st.Y v (S.r A)) (i : ι) : (T i).st.Y v ((T i).r A) :=
  if h : p i then ((a i h).loc v).pt y else 0

/-- Arrow a.e., converging to a limit arrow b. -/
structure ALim (b : Arrow S (scene U T)) : Prop where
  gen {A : F} {x : S.st.X (S.r A)} (hx : Center x) :
    Lim (aGen p a x) (b.gen.pt x).val
  loc {A : F} (v : P) {x : S.st.Y v (S.r A)} (hx : Center x) :
    Lim (aLoc p a v x) ((b.loc v).pt x)

/-- Can take limit of arrows if generic images are tight in the limit. -/
lemma exists_arrow (h : ∀ {A : F} (x : S.st.X (S.r A)), Center x →
    ∃ z : (scene U T).st.X ((scene U T).r A), Lim (aGen p a x) z.val) :
    ∃ b, ALim p a b := by
  choose! g hg using @h
  let gen : Link S (scene U T) S.st.X (scene U T).st.X := {
    pt := g
    zero := fun _ => Region.ext <| (hg _ center_zero).eq_of_ae lim_zero (by
      filter_upwards [p.often] with i hi
      simp only [aGen, dite_eq_left hi]
      exact (a i hi).gen.zero _)
    center := fun hx => (hg _ hx).center (by
      filter_upwards [p.often] with i hi
      simp only [aGen, dite_eq_left hi]
      exact (a i hi).gen.center hx)
    metric := fun hx hy => tendsto_nhds_unique ((hg _ hx).dist (hg _ hy))
      (tendsto_const_nhds.congr' (by
        filter_upwards [p.often] with i hi
        simp only [aGen, dite_eq_left hi]
        exact ((a i hi).gen.metric hx hy).symm))
    act := fun e hx => Region.ext <| (hg _ (hx.act _)).eq_of_ae
      ((hg _ hx).gact (fun i => (T i).r.map e)) (by
        filter_upwards [p.often] with i hi
        simp only [aGen, dite_eq_left hi]
        exact (a i hi).gen.act e hx)
    ten := fun hx hy => Region.ext <| (hg _ ((hx.ten hy).act _)).eq_of_ae
      (((hg _ hx).gten (hg _ hy)).gact (fun i => (T i).r.zip _ _)) (by
        filter_upwards [p.often] with i hi
        simp only [aGen, dite_eq_left hi]
        exact (a i hi).gen.ten hx hy)
  }
  have local_exists (v : P) {A} (x : S.st.Y v (S.r A)) (hx : Center x) :
      ∃ z : (scene U T).st.Y v ((scene U T).r A), Lim (aLoc p a v x) z := by
    have hn : Near U (aLoc p a v x) 0 := by
      use size x
      filter_upwards [p.often] with i hi
      rw [aLoc, dite_eq_left hi]
      exact (((a i hi).loc v).size_eq hx).le
    exact ⟨_, hn.lim_pt⟩
  choose! l hl using @local_exists
  let loc (v : P) : Link S (scene U T) (S.st.Y v) ((scene U T).st.Y v) := {
    pt := l v
    zero := fun _ => (hl v _ center_zero).eq_of_ae lim_zero (by
      filter_upwards [p.often] with i hi
      simp only [aLoc, dite_eq_left hi]
      exact ((a i hi).loc v).zero _)
    center := fun hx => (hl v _ hx).center (by
      filter_upwards [p.often] with i hi
      simp only [aLoc, dite_eq_left hi]
      exact ((a i hi).loc v).center hx)
    metric := fun hx hy => tendsto_nhds_unique ((hl v _ hx).dist (hl v _ hy))
      (tendsto_const_nhds.congr' (by
        filter_upwards [p.often] with i hi
        simp only [aLoc, dite_eq_left hi]
        exact (((a i hi).loc v).metric hx hy).symm))
    act := fun e hx => (hl v _ (hx.act _)).eq_of_ae
      ((hl v _ hx).gact (fun i => (T i).r.map e)) (by
        filter_upwards [p.often] with i hi
        simp only [aLoc, dite_eq_left hi]
        exact ((a i hi).loc v).act e hx)
    ten := fun hx hy => (hl v _ ((hx.ten hy).act _)).eq_of_ae
      (((hl v _ hx).gten (hl v _ hy)).gact (fun i => (T i).r.zip _ _)) (by
        filter_upwards [p.often] with i hi
        simp only [aLoc, dite_eq_left hi]
        exact ((a i hi).loc v).ten hx hy)
  }
  refine ⟨⟨gen, loc, ?_, ?_⟩, fun hx => hg _ hx, fun v _ hx => hl v _ hx⟩
  · intro A x v hx
    apply (hl v _ ((S.st.center_R v x).mpr hx)).eq_of_ae ((hg x hx).gR v)
    filter_upwards [p.often] with i hi
    simp only [aLoc, aGen, dite_eq_left hi]
    exact (a i hi).solar v hx
  · intro A x hx
    apply stage_le (hg _ hx)
    filter_upwards [p.often] with i hi
    simp only [aGen, dite_eq_left hi]
    exact (a i hi).height hx

lemma ALim.sync {p : G.Patch U} {a : ∀ i, p i → Arrow S (T i)}
    {b : Arrow S (scene U T)} (hb : ALim p a b) {n}
    (h : ∀ᶠ i in U, ∀ hi, (a i hi).Sync n) : b.Sync n := by
  refine ⟨⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · intro A x hx
    refine Region.ext <| (hb.gen (hx.act _)).eq_of_ae
      ((hb.gen hx).gact (fun i => (T i).f.gate n A)) ?_
    filter_upwards [p.often, h] with i hi hs
    simp only [aGen, dite_eq_left hi]
    exact ((hs hi).gen).gate hx
  · intro A B x hx
    rw [scene_part]
    refine Region.ext <| (hb.gen (hx.act _)).eq_of_ae
      ((hb.gen hx).gact (fun i => (T i).f.part n A B)) ?_
    filter_upwards [p.often, h] with i hi hs
    simp only [aGen, dite_eq_left hi]
    exact ((hs hi).gen).part hx
  · intro A x hx
    refine (hb.loc v (hx.act _)).eq_of_ae
      ((hb.loc v hx).gact (fun i => (T i).f.gate n A)) ?_
    filter_upwards [p.often, h] with i hi hs
    simp only [aLoc, dite_eq_left hi]
    exact ((hs hi).loc v).gate hx
  · intro A B x hx
    rw [scene_part]
    refine (hb.loc v (hx.act _)).eq_of_ae
      ((hb.loc v hx).gact (fun i => (T i).f.part n A B)) ?_
    filter_upwards [p.often, h] with i hi hs
    simp only [aLoc, dite_eq_left hi]
    exact ((hs hi).loc v).part hx

/-- Sufficient if generic images are normal. -/
lemma exists_arrow_of_normal [StrikeAPI] [DisplAPI.{1}]
    (h : ∀ i hi {A} (x : S.st.X (S.r A)), Center x → Normal ((a i hi).gen.pt x)) :
    ∃ b, ALim p a b := by
  apply exists_arrow
  intro A x hx
  have hn : Near U (aGen p a x) 0 := by
    use size x
    filter_upwards [p.often] with i hi
    rw [aGen, dite_eq_left hi]
    exact ((a i hi).gen.size_eq hx).le
  obtain ⟨z, hz, -⟩ := exists_normal_of_normal
    (R := fun i => (T i).st) (A := (scene U T).r A) hn (by
      filter_upwards [p.often] with i hi
      rw [aGen, dite_eq_left hi]
      exact h i hi x hx)
  exact ⟨_, hz⟩

variable (a : ∀ i, Arrow S (T i))

omit [Free U] [ResetAPI] in
lemma aGen_top (x : S.st.X (S.r A)) :
    aGen (U := U) ⊤ (fun i _ => a i) x = fun i => (a i).gen.pt x :=
  funext fun _ => dite_eq_left trivial

omit [Free U] [ResetAPI] in
lemma aLoc_top (v : P) (y : S.st.Y v (S.r A)) :
    aLoc (U := U) ⊤ (fun i _ => a i) v y = fun i => ((a i).loc v).pt y :=
  funext fun _ => dite_eq_left trivial

section pow

variable {R : ι → Stage ν}

lemma pow_rel (A : (stage U R).F) (n : ℕ) :
    ∃ g : powReg A n ⟶ᵍ (show (stage U R).F from fun i => powReg (A i) n),
      ∀ (x : ∀ i, (R i).X (A i)) (a : (stage U R).X A), Lim x a.val →
        Lim (fun i => powPt (x i) n) (g ▷ᵍ powPt a n).val := by
  let D := (stage U R).F
  induction n with
  | zero =>
    refine ⟨D.id D.unit, fun _ _ _ => ?_⟩
    simp only [powPt_zero, Web.act_zero]
    exact lim_zero
  | succ n ih =>
    obtain ⟨g, h⟩ := ih
    refine ⟨D.id A ⊠ᵍ g, fun x a ha => ?_⟩
    change Lim (fun i => x i ⊗ᵍ powPt (x i) n)
      (((stage U R).F.id A ⊠ᵍ g) ▷ᵍ (a ⊗ᵍ powPt a n)).val
    rw [Web.act_par, Web.act_id]
    exact ha.gten (h x a ha)

lemma pow_assembly (A B : (stage U R).F) (n : ℕ) (p : G.Patch U)
    (g : ∀ i, p i → powReg (B i) n ⟶ᵍ A i) :
    ∃ w : powReg B n ⟶ᵍ A,
      ∀ {x : ∀ i, (R i).X (A i)} {y : ∀ i, (R i).X (B i)}
        {a : (stage U R).X A} {b : (stage U R).X B},
        Lim x a.val → Lim y b.val →
        (∀ i hi, g i hi ▷ᵍ powPt (y i) n = x i) →
        w ▷ᵍ powPt b n = a := by
  obtain ⟨f, hf⟩ := pow_rel B n
  refine ⟨f ≫ᵍ gate p g, ?_⟩
  intro x y a b ha hb h
  rw [Web.act_seq]
  refine Region.ext <| ((hf y b hb).gmove p g).eq_of_ae ha ?_
  filter_upwards [p.often] with i hi
  rw [move_on _ hi, h]

end pow

end OAI.NumberTheory.HeckeWeil.G.Ultra
