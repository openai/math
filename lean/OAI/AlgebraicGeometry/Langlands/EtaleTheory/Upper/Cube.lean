module
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Deck

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Envelope
public import OAI.NumberTheory.Langlands.AG.ChowLemma
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Transform.FourierBound
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.CompactAdic

/-! Iteration on cubes; proper schemes over an affine. -/

set_option autoImplicit false

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory NumberTheory.Langlands.AG Space Site Set Filter

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc}
  (Ω : Type) [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
  (ι : ℚ_[ℓ] →+* ℂ)

@[expose] public def Bound (A : Adic ℓ etale X) (d : ℕ) : Prop :=
  ∀ n, 0 < n → ∀ x : spec Ω ⟶ X, ∀ h : GFFixed p n x,
    ∀ z ∈ color ι A h, ‖z‖ ≤ Real.sqrt ((p:ℝ)^n) ^ d

variable {Ω p ι} {d : ℕ}

lemma Bound.iso {A B : Adic ℓ etale X} (b : Bound Ω p ι A d) (e : A.Iso B) :
    Bound Ω p ι B d := by
  intro _ hn x h
  rw [← color_iso ι h e]
  exact b _ hn _ _

variable [Inputs]


lemma stalk [IsScheme X] (inv : InvertibleOn X ℓ) (s : Disk)
    {F : Adic ℓ etale (Lyn X)} (a : F.Good) (r : Envelope s.Ω s.p ι F)
    (b : Bound s.Ω s.p ι F d)
    (j : s.base ⟶ X) (i) :
    ∀ z ∈ color ι (row F i) (s.x_fixed.comp j), ‖z‖ ≤ Real.sqrt s.q ^ (d+i) := by
  let v := Lyn.map j
  have inject : Function.Injective (fun x => s.z x ≫ v) := by
    intro x y e
    exact s.z_injective ((Lyn.pullback j).hom_ext e ((s.z_proj x).trans (s.z_proj y).symm))
  obtain ⟨G,g,r⟩ := r
  obtain ⟨S,c,t⟩ := eventually_iff_exists_mem.mp (inject.tendsto_cofinite.eventually r)
  have hs : 0 < Real.sqrt s.q ^ d := pow_pos (Real.sqrt_pos.mpr s.qpos) d
  rw [← color_pull _ _ _ s.x_fixed, color_iso _ _ (base inv F j i), pow_add]
  refine Transform.curve (inv.pull j) ι (a.pull v) (g.pull v) c ?_ hs ?_ ?_ i
  · intro n u hu
    show ((color ι _ (s.z_fixed u)).sum + (color ι _ (s.z_fixed u)).sum).im = 0
    rw [Complex.add_im,color_pull,color_pull]
    exact t _ hu _ (s.dpos n) _
  · intro n u _
    change ∀ z ∈ color ι (F.pull v) _, _
    have sq (k : ℕ) : Real.sqrt (s.q^k) = Real.sqrt s.q ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg s.qpos.le _),ih]
    rw [color_pull, ← pow_mul, mul_comm d, pow_mul, ← sq,
      Disk.q, ← pow_mul]
    exact b _ (s.dpos n) _ _
  · rw [tip,color_pull]; exact b _ s.pos _ _

lemma rise [IsScheme X] (inv : InvertibleOn X ℓ)
    {F : Adic ℓ etale (Lyn X)} (a : F.Good) (r : Envelope Ω p ι F)
    (b : Bound Ω p ι F d) (i) :
    Bound Ω p ι (row F i) (d+i) := by
  intro n hn x h
  let s : Disk := { Ω,p,d:=n,pos:=hn }
  obtain ⟨j,rfl⟩ := h.descend
  exact stalk inv s a r b j i

variable [ChowLemma]

lemma cube [NoetherianScheme X] (inv : InvertibleOn X ℓ) {m : ℕ}
    {F : Adic ℓ etale (Cube (m+1) X)} (a : F.Good) (r : Envelope Ω p ι F)
    (b : Bound Ω p ι F d) (i) :
    Bound Ω p ι (F.image (Cube.π (m+1) X) i) (d+i) := by
  induction m generalizing d i with
  | zero =>
    have e : Cube.π (0+1) X = Lyn.π X := Category.comp_id _
    rw [e]
    exact rise inv a r b i
  | succ m ih =>
    change Adic ℓ etale (Lyn (Cube (m+1) X)) at F
    have pr := ChowLemma.properCube (m+1) X
    have := pr.finiteType.noetherian
    have v := inv.pull (Cube.π (m+1) X)
    intro n hn x h
    apply color_comp ι h (Lyn.π _) (Cube.π (m+1) X) F
      (fun i j => ((a.row v i).image pr inv j).tight _) i (fun z => ‖z‖ ≤ Real.sqrt ((p:ℝ)^n) ^ (d+i))
    rintro k l rfl
    rw [← add_assoc]
    exact ih (a.row v k) (r.row v a k) (rise v a r b k) l n hn x h

variable (Ω p ι) in
def Bright (A : Adic ℓ etale X) :=
  ∀ n, 0 < n → ∀ x : spec Ω ⟶ X, ∀ h : GFFixed p n x,
    color ι A h = 0 ∨ color ι A h = {1}

omit [Inputs] [ChowLemma] in
lemma Bright.conditions {A : Adic ℓ etale X} (b : Bright Ω p ι A) :
    Envelope Ω p ι A ∧ Bound Ω p ι A 0 := by
  constructor
  · apply Clean.envelope
    exact Eventually.of_forall fun x n hn h => by
      rcases b _ hn _ h with e|e <;> simp [phase,e]
  · intro n hn x h
    rcases b _ hn _ h with e|e <;> simp [e]

omit [Inputs] [ChowLemma] in
lemma Bright.split {A : Adic ℓ etale X} (b : Bright Ω p ι A) {U} (m : Break A U) :
    Bright Ω p ι m.inner ∧ Bright Ω p ι m.outer := by
  constructor
  · intro n hn x h
    by_cases k : spot x ∈ U
    · rw [m.inside _ _ k]; exact b _ hn _ h
    · exact .inl (m.west.color _ _ k)
  · intro n hn x h
    by_cases k : spot x ∈ U
    · exact .inl (m.east.color _ _ (not_not_intro k))
    · rw [m.outside _ _ k]; exact b _ hn _ h

variable {f : X ⟶ Y} [NoetherianScheme Y]

lemma single (inv : InvertibleOn Y ℓ) (aff : IsAffine Y) (pr : Proper f)
    {A : Adic ℓ etale X} (a : A.Good) (b : Bright Ω p ι A)
    {R : Type} [CommRing R] [IsNoetherianRing R] {j : spec R ⟶ X}
    (hj : Immersion j) (w : Held A (range (ptMap j))) (i) :
    Bound Ω p ι (A.image f i) i := by
  have := pr.finiteType.noetherian
  have ft : FiniteType j := by
    refine ⟨?_,quasiCompact_of_noetherian _⟩
    obtain ⟨_,_,_,c,o,rfl⟩ := hj
    exact c.finiteMap.finiteType.locallyFiniteType.comp (o.locally _)
  obtain ⟨m,g,k,e⟩ := ChowLemma.embed aff (IsAffine.spec _) (ft.comp pr.finiteType)
  obtain ⟨g,k,e⟩ : ∃ g, Immersion g ∧ g ≫ Cube.π (m+1) Y = j ≫ f := by
    refine ⟨g ≫ Lyn.top _, k.comp (Lyn.facts _).top_closed.immersion, ?_⟩
    change (g ≫ Lyn.top _) ≫ Lyn.π _ ≫ Cube.π m Y = _
    rw [Category.assoc, ← Category.assoc (Lyn.top _), Lyn.top_π,Category.id_comp,e]
  have pr' := ChowLemma.properCube (m+1) Y
  have := pr'.finiteType.noetherian
  have w' : A.Extension j (A.pull j) :=
    ⟨fun n v s => w v (mt (Pt.hit_immersion hj).mpr s) n, .refl _⟩
  have t := (A.pull j).extension (embedded k)

  have light : Bright Ω p ι ((A.pull j).extend (embedded k)) := by
    intro n hn x h
    by_cases hx : spot x ∈ range (ptMap g)
    · obtain ⟨z,s,rfl⟩ := back k x h hx
      rw [← color_pull _ _ _ s,color_iso _ _ t.iso,color_pull]
      exact b _ hn _ _
    · exact .inl ((held t.support).color _ _ hx)
  obtain ⟨env,bd⟩ := light.conditions
  have z := cube inv (t.good k (a.pull _)) env bd i
  rw [zero_add] at z
  exact z.iso (Adic.compact_image k hj pr' pr e inv t w' i)

omit [Inputs] [ChowLemma] in
lemma split_hold {A : Adic ℓ etale X} {Z U} (w : Held A Z) (m : Break A U) :
    Held m.inner (Z ∩ U) ∧ Held m.outer (Z \ U) := by
  constructor
  · intro v h
    by_cases k : v.loc ∈ U
    · exact fun n => ⟨fun _ _ => (m.ses n v).inj ((w v (fun z => h ⟨z,k⟩) n).allEq _ _)⟩
    · exact m.west v k
  · intro v h
    by_cases k : v.loc ∈ U
    · exact m.east v (not_not_intro k)
    · intro n
      constructor
      intro x y
      obtain ⟨x,rfl⟩ := (m.ses n v).surj x
      obtain ⟨y,rfl⟩ := (m.ses n v).surj y
      rw [(w v (fun z => h ⟨z,k⟩) n).allEq x y]


public lemma proper_bound (inv : InvertibleOn Y ℓ) (aff : IsAffine Y)
    (pr : Proper f) (i : ℕ) :
    Bound Ω p ι ((Adic.unit ℓ etale X).image f i) i := by
  have := pr.finiteType.noetherian
  let P (Z : Set X.Pt) :=
    ∀ (A : Adic ℓ etale X), A.Good → Bright Ω p ι A → Held A Z →
      Bound Ω p ι (A.image f i) i
  suffices h : P univ from h _ (Adic.good_unit ..) (fun _ _ _ _ => .inr (color_unit ..))
    (fun _ k => (k trivial).elim)
  apply peel
  · intro A _ _ w n _ x h
    have z (n) : (A.obj n).Blank := fun v => w v (notMem_empty _) n
    rw [zero_color _ _ (fun n => (z n).image f i _)]
    simp
  · intro Z c ih R _ _ _ j hj U o e A a b w n hn x h z hz
    obtain ⟨m⟩ := break_open a o
    obtain ⟨u,v⟩ := b.split m
    obtain ⟨s,t⟩ := split_hold w m
    rcases Multiset.mem_add.mp (Multiset.mem_of_le (color_exact ι h
      (m.ses.image_exact_middle f i) ((m.goodW.image pr inv i).tight _)
      ((m.goodE.image pr inv i).tight _)) hz) with g|g
    · rw [← e] at s
      exact single inv aff pr m.goodW u hj s i n hn x h z g
    · refine ih _ ⟨sdiff_subset,?_⟩ (c.sdiff o) _ m.goodE v t n hn x h z g
      obtain ⟨_,a,b⟩ := e ▸ range_nonempty (ptMap j)
      exact fun f => (f a).2 b

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
