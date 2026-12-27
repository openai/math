module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# Certificates for plots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

open Raw

variable {L M : Obj G P} {X Y : Space G P} {p q r : Price G}

namespace Pack

def cost (S E : Pack L) := fee (fun i => h (S i) (E i))

variable (S E F : Pack L)

theorem cost_zero (h : S.body ⊆ E.body) : cost S E = 0 := fee_small (body_subset.mp h)

theorem cost_triangle : cost S F ≤ cost S E + cost E F := by
  rw [cost,cost,cost,← fee_add]
  exact fee_mono fun _ => h_triangle ..

theorem cost_left {S E : Pack L} (h : S.body ⊆ E.body) (F : Pack L) :
    S.cost F ≤ E.cost F := by simpa [cost_zero _ _ h] using cost_triangle S E F

theorem cost_right {E F : Pack L} (h : F.body ⊆ E.body) :
    S.cost E ≤ S.cost F := by simpa [cost_zero _ _ h] using cost_triangle S F E

@[simp] theorem cost_inf : S.cost (S ⊓ E) = S.cost E := by simp [cost]

theorem cost_image (f : Raw L M) (T : Pack M) :
    (S.image f).cost T = S.cost (T.preimage f) := by simp [cost,h_image]

theorem cost_image_le (f : Raw L M) :
    (S.image f).cost (E.image f) ≤ S.cost E := fee_mono fun _ => h_image_le ..

theorem cost_prod (T : Pack M) (V : Pack (L.prod M)) :
    S.cost (V.image p1) + T.cost (V.preimage i2) ≤ (S.prod T).cost V := by
  rw [cost,cost,← fee_add]
  exact fee_mono fun _ => h_lower ..

end Pack

structure Plot (S : Pack L) (φ : Pre L → X) : Prop where
  zero : φ 0 = 0
  op (u : Op G P) ⦃x : Pre L⦄ : x ∈ S.body → φ (u • x) = u • φ x

variable {S : Pack L} {T : Pack M} {φ ψ : Pre L → X}

namespace Plot

theorem mono (h : Plot S φ) {E : Pack L} (he : E.body ⊆ S.body) : Plot E φ :=
  ⟨h.zero,fun u _ hx => h.op u (he hx)⟩

theorem pull (h : Plot S φ) (f : Raw M L) (hf : Set.MapsTo f.run T.body S.body) :
    Plot T (fun x => φ (f.run x)) :=
  ⟨by simp [h.zero],fun u _ hx => by simp [h.op u (hf hx)]⟩

theorem map (h : Plot S φ) (f : X ⟶ Y) : Plot S (fun x => f (φ x)) :=
  ⟨by simp [h.zero],fun u _ hx => by simp [h.op u hx]⟩

theorem add (h : Plot S φ) (k : Plot S ψ) : Plot S (fun x => φ x + ψ x) :=
  ⟨by simp [h.zero,k.zero],fun u _ hx => by simp [h.op u hx,k.op u hx,smul_add]⟩

theorem sub (h : Plot S φ) (k : Plot S ψ) : Plot S (fun x => φ x - ψ x) :=
  ⟨by simp [h.zero,k.zero],fun u _ hx => by simp [h.op u hx,k.op u hx,smul_sub]⟩

theorem left (h : Plot S φ) (T : Pack M) :
    Plot (S.prod T) (fun x => φ (p1.run x)) :=
  h.pull _ (fun _ hx => (Pack.mem_prod.mp hx).1)

theorem right (h : Plot S φ) (T : Pack M) :
    Plot (T.prod S) (fun x => φ (p2.run x)) :=
  h.pull _ (fun _ hx => (Pack.mem_prod.mp hx).2)

theorem factor (h : Plot S φ) (f : Y ⟶ X) (hf : Reflects f)
    (he : ∀ x ∈ S.body, φ x ∈ Set.range f) :
    ∃ μ, Plot S μ ∧ ∀ x ∈ S.body, f (μ x) = φ x := by
  choose! μ k using he
  refine ⟨μ, ⟨hf.inj ?_, fun u _ hx => hf.inj ?_⟩, k⟩
  · rw [k _ S.zero_mem,h.zero,map_zero]
  · rw [k _ (Pack.op_mem u hx),app_op,k _ hx,h.op u hx]

end Plot

theorem joint (r : Pre L → Pre M → Prop)
    (h : ∀ x ∈ S.body, ∃ y, r x y)
    (e : ∀ x ∈ S.body, ∀ y, r x y → ∀ u : Op G P, r (u • x) (u • y)) :
    ∃ V : Pack (L.prod M), p1.run '' V.body = S.body ∧
      ∀ z ∈ V.body, r (p1.run z) (p2.run z) := by
  obtain ⟨x,k⟩ := S.generic
  have hx : x ∈ S.body := by rw [k]; exact MulAction.mem_orbit_self x
  obtain ⟨y,hy⟩ := h x hx
  refine ⟨Pack.orbit (x.pair y), ?_⟩
  rw [Pack.orbit_body,k]
  refine ⟨Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u, by simp⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,by simp⟩
  · rintro _ ⟨u,rfl⟩
    simpa using! e _ hx y hy u

theorem Plot.over (h : Plot S φ) {μ : Pre M → X} (k : Plot T μ)
    (he : ∀ x ∈ S.body, φ x ∈ μ '' T.body) :
    ∃ V : Pack (L.prod M), p1.run '' V.body = S.body ∧
      ∀ z ∈ V.body, p2.run z ∈ T.body ∧ μ (p2.run z) = φ (p1.run z) :=
  joint _ he fun _ hx _ hy u => ⟨Pack.op_mem u hy.1,
    by rw [k.op u hy.1,h.op u hx,hy.2]⟩

def Upper (A B : Set X) (p : Price G) : Prop :=
  ∀ ⦃L : Obj G P⦄ ⦃S : Pack L⦄ ⦃φ : Pre L → X⦄, Plot S φ → Set.MapsTo φ S.body A →
    ∃ E, S.cost E ≤ p ∧ E.body ⊆ S.body ∧ Set.MapsTo φ E.body B

def Lower (A B : Set X) (p : Price G) : Prop :=
  ∃ (L : Obj G P) (S : Pack L) (φ : Pre L → X),
    Plot S φ ∧ Set.MapsTo φ S.body A ∧
    ∃ E, p ≤ S.cost E ∧ ∀ x ∈ S.body, φ x ∈ B → x ∈ E.body

variable {A B C D : Set X}

namespace Upper

theorem mono (h : Upper A B p) (ha : C ⊆ A) (hb : B ⊆ D) : Upper C D p := by
  intro _ _ _ k l
  obtain ⟨E,e,s,m⟩ := h k (fun _ hx => ha (l hx))
  exact ⟨E,e,s,fun _ hx => hb (m hx)⟩

theorem trans (h : Upper A B p) (k : Upper B C q) : Upper A C (p+q) := by
  intro _ _ _ g l
  obtain ⟨E,e,s,m⟩ := h g l
  obtain ⟨F,f,t,n⟩ := k (g.mono s) m
  exact ⟨F, (Pack.cost_triangle ..).trans (add_le_add e f), t.trans s,n⟩

theorem via (h : Upper A B p) (f : Y ⟶ X) {A' B' : Set Y}
    (ha : Set.MapsTo f A' A) (hb : ∀ x, f x ∈ B → x ∈ B') :
    Upper A' B' p := by
  intro _ _ _ k l
  obtain ⟨E,e,s,m⟩ := h (k.map f) (fun _ hx => ha (l hx))
  exact ⟨E,e,s,fun _ hx => hb _ (m hx)⟩

/-- Descend a sufficient test along a surjection of domains. -/
theorem descend (f : Raw M L) (hf : f.run '' T.body = S.body)
    (D : Pack M) (hd : T.cost D ≤ p)
    (hm : ∀ y ∈ T.body, y ∈ D.body → φ (f.run y) ∈ B) :
    ∃ E, S.cost E ≤ p ∧ E.body ⊆ S.body ∧ Set.MapsTo φ E.body B := by
  refine ⟨(T ⊓ D).image f, ?_, ?_⟩
  · have e : S.body ⊆ (T.image f).body := by rw [Pack.image_body,hf]
    refine (Pack.cost_left e _).trans ((Pack.cost_image_le ..).trans ?_)
    simpa
  · rw [Pack.image_body, Pack.inf_body, ← hf]
    refine ⟨Set.image_mono Set.inter_subset_left, ?_⟩
    rintro _ ⟨y,⟨h,k⟩,rfl⟩
    exact hm y h k

theorem by_plot (h : Plot S φ) (ha : A ⊆ φ '' S.body)
    (E : Pack L) (he : S.cost E ≤ p) (hb : ∀ x ∈ S.body, x ∈ E.body → φ x ∈ B) :
    Upper A B p := by
  intro _ _ _ k l
  obtain ⟨V,s,m⟩ := k.over h (fun _ hx => ha (l hx))
  refine descend p1 s (E.preimage p2) ?_ (fun z hz hy => ?_)
  · rw [← Pack.cost_image]
    refine (Pack.cost_left ?_ _).trans he
    rw [Pack.image_body]
    exact Set.image_subset_iff.mpr fun z hz => (m z hz).1
  · rw [← (m z hz).2]
    exact hb _ (m z hz).1 (Pack.mem_preimage.mp hy)

end Upper

namespace Lower

theorem le (h : Lower A B p) (k : Upper A B q) : p ≤ q := by
  obtain ⟨_,_,_,g,l,E,e,s⟩ := h
  obtain ⟨F,f,t,m⟩ := k g l
  exact e.trans ((Pack.cost_right _ (fun _ hx => s _ (t hx) (m hx))).trans f)

/-- Lift a lower witness to another plot through an arrow. -/
theorem lift (h : Lower A B p) (f : Y ⟶ X)
    {μ : Pre M → Y} (k : Plot T μ) (ha : A ⊆ f '' (μ '' T.body)) :
    Lower (μ '' T.body) (f ⁻¹' B) p := by
  obtain ⟨_,S,φ,g,l,E,e,s⟩ := h
  rw [Set.image_image] at ha
  obtain ⟨V,t,m⟩ := g.over (k.map f) (fun _ hx => ha (l hx))
  have b : (V.image p1).body = S.body := by rw [Pack.image_body,t]
  refine ⟨_,V,_,k.pull p2 (fun _ hx => (m _ hx).1),
    fun _ hx => Set.mem_image_of_mem μ (m _ hx).1, E.preimage p1,
    by rw [← Pack.cost_image]; exact e.trans (Pack.cost_left b.ge _),
    fun z hz w => Pack.mem_preimage.mpr (s _ (b ▸ Pack.run_mem p1 hz) ?_)⟩
  rw [← (m z hz).2]; exact w

/-- Product argument: independent plots summed, second through f. -/
theorem product (h : Lower A B p) (f : Y ⟶ X) {A' B' : Set Y}
    (k : Lower A' B' q) (u : Upper C D r)
    (ha : ∀ x ∈ A, ∀ y ∈ A', x + f y ∈ C)
    (hb : ∀ x ∈ A, ∀ y ∈ A', x + f y ∈ D → x ∈ B)
    (hc : ∀ y ∈ A', f y ∈ D → y ∈ B') :
    p + q ≤ r := by
  obtain ⟨_,S,φ,g,l,E,e,s⟩ := h
  obtain ⟨_,T,ψ,j,m,F,b,t⟩ := k
  obtain ⟨V,v,i,d⟩ := u ((g.left T).add ((j.right S).map f))
    (fun _ hx => ha _ (l (Pack.mem_prod.mp hx).1) _ (m (Pack.mem_prod.mp hx).2))
  refine le_trans ?_ ((Pack.cost_prod ..).trans v)
  refine add_le_add (e.trans (Pack.cost_right _ ?_)) (b.trans (Pack.cost_right _ ?_))
  · rw [Pack.image_body]
    rintro _ ⟨_,hx,rfl⟩
    obtain ⟨hy,hz⟩ := Pack.mem_prod.mp (i hx)
    exact s _ hy (hb _ (l hy) _ (m hz) (d hx))
  · intro y hy
    have x := Pack.mem_preimage.mp hy
    have hT : y ∈ T.body := by simpa using (Pack.mem_prod.mp (i x)).2
    exact t _ hT (hc _ (m hT) (by simpa [g.zero] using d x))

end Lower

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
