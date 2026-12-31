module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse

/-!
# Internal Hom from finite locally constant

Definitional stalk formula and pullbacks.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

set_option autoImplicit false

open CategoryTheory Site Function Filter Topology

variable {S : Site} {X U V : Spc} {F G : Sh S X}

def respects (F G : Sh S X) (u : U ⟶ X)
    (f : ∀ p, F.pt (Pt.map p u) →+ G.pt (Pt.map p u)) : Prop :=
  ∀ ⦃V⦄ (v : V ⟶ U) ⦃s⦄, F.Mem (v ≫ u) s →
    G.Mem (v ≫ u) (fun p => f (p.map v) (s p))

variable {I : Type*} {u : U ⟶ X} {s : I → ∀ p, F.pt (Pt.map p u)}

private lemma respect_congr {x y : ∀ p, G.pt (Pt.map p u)}
    (h : G.Mem u x) (he : ∀ p, x p = y p) : G.Mem u y :=
  funext he ▸ h

lemma respects_of_cover (hs : ∀ i, F.Mem u (s i))
    (he : ∀ p, Surjective (fun i => s i p))
    {f : ∀ p, F.pt (Pt.map p u) →+ G.pt (Pt.map p u)}
    (h : ∀ i, G.Mem u (fun p => f p (s i p))) : respects F G u f := by
  intro V v t ht
  refine G.mem_local _ fun p => ?_
  obtain ⟨i,e⟩ := he (p.map v) (t p)
  obtain ⟨_,w,hw,eq,r,rfl⟩ := Pt.eventually_iff.mp (eventually_eq (F.mem_pull (hs i) v) ht e)
  refine ⟨_,_,hw,?_,r,rfl⟩
  exact respect_congr (G.mem_pull (h i) (w ≫ v)) (fun q => congrArg (f _) (eq q))

def GroupFrame (F : Sh S X) (u : U ⟶ X) : Prop :=
  ∃ M : Ab, Finite M ∧ ∃ e : ∀ p, M ≃+ F.pt (Pt.map p u),
    ∀ i, F.Mem u (fun p => e p i)

lemma GroupFrame.base (h : F.GroupFrame u) (v : V ⟶ U) :
    F.GroupFrame (v ≫ u) := by
  obtain ⟨_,hm,e,he⟩ := h
  exact ⟨_,hm,fun p => e (p.map v),fun i => F.mem_pull (he i) v⟩

private lemma additive_table (M : Ab) [Finite M]
    {t : M → ∀ p, G.pt (Pt.map p u)} (ht : ∀ i, G.Mem u (t i))
    {p} (f : M →+ G.pt (Pt.map p u)) (hf : ∀ i, t i p = f i) :
    ∀ᶠ q in 𝓝 p, ∃ g : M →+ G.pt (Pt.map q u), ∀ i, g i = t i q := by
  have a (i j) : ∀ᶠ q in 𝓝 p, t (i+j) q = t i q + t j q :=
    eventually_eq (ht _) (G.add_mem (ht i) (ht j)) (by simp [hf])
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (a i)] with q h
  exact ⟨AddMonoidHom.mk' (fun i => t i q) h,fun _ => rfl⟩

/-- Lift a homomorphism into a stalk to an additive family of sections. -/
lemma repr_group (G : Sh S X) (M : Ab) [Finite M]
    (P : ∀ p, (M →+ G.pt p) → Prop)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u →
      ∀ t : ∀ q, M →+ G.pt (Pt.map q u), (∀ i, G.Mem u (fun q => t q i)) →
        ∀ q, P (Pt.map q u) (t q)) :
    ∀ p f, P p f := by
  suffices ∀ p (x : M → G.pt p) (f : M →+ G.pt p), (∀ i, x i = f i) → P p f from
    fun p f => this p f f fun _ => rfl
  refine repr_family (fun _ => G) (𝟙 X) _ fun u hu s hs p f hf => ?_
  obtain ⟨_,v,hv,g,p,rfl⟩ := Pt.eventually_iff.mp (additive_table M hs f hf)
  choose t ht using g
  have : f = t p := by ext i; rw [ht]; exact (hf i).symm
  subst f
  refine h _ (S.comp hv hu) t (fun i => ?_) p
  exact respect_congr (G.mem_pull (hs i) v) (fun q => (ht q i).symm)

lemma FinLisse.frame_add (h : F.FinLisse) :
    ∀ p : S.Pt X, p.Near fun u => F.GroupFrame u := by
  have := h.finite
  suffices ∀ (M : Ab) [Finite M] (p) (f : M →+ F.pt p), Bijective f →
      Pt.Near p fun u => F.GroupFrame u from fun p => this _ p (.id _) bijective_id
  intro M _
  refine F.repr_group M _ (fun u hu t ht p hp => ?_)
  obtain ⟨_,v,hv,e,q,rfl⟩ := Pt.eventually_iff.mp (h.persist ht hp)
  exact ⟨_,_,S.comp hv hu,⟨M,inferInstance,fun r => AddEquiv.ofBijective _ (e r),
    fun i => F.mem_pull (ht i) _⟩,q,rfl⟩

open NumberTheory.Langlands.AG.Space

variable {f : ∀ p, F.pt (Pt.map p u) →+ G.pt (Pt.map p u)}

lemma respects.pull (h : respects F G u f) (v : V ⟶ U) :
    respects F G (v ≫ u) (fun p => f (p.map v)) :=
  fun _ w => h (w ≫ v)

lemma respects_of_local
    (h : ∀ p : S.Pt U, p.Near fun v => respects F G (v ≫ u) (fun q => f (q.map v))) :
    respects F G u f := by
  intro V v t ht
  refine G.mem_local _ fun p => ?_
  obtain ⟨_,w,hw,g,q,e⟩ := h (p.map v)
  obtain ⟨r,rfl,_⟩ := Pt.through e.symm
  have aux : respects F G ((pb.fst v w ≫ v) ≫ u) (fun q => f (q.map (pb.fst v w ≫ v))) := by
    rw [pb.condition]; exact g.pull _
  exact ⟨_,_,S.fst v hw,aux (𝟙 _) (F.mem_pull ht (pb.fst v w)),r,rfl⟩

lemma respects.zero (h : respects F G u f) (l : F.FinLisse) (p) (z : f p = 0) :
    ∀ᶠ q in 𝓝 p, f q = 0 := by
  obtain ⟨_,v,hv,⟨J,_,t,ht,e⟩,p,rfl⟩ := (l.pull u).frame p
  refine Pt.eventually_of_chart hv ?_
  have a i := eventually_zero (h v (ht i)) (p := p) (by rw [z]; rfl)
  filter_upwards [eventually_all.mpr a] with q hq
  ext x
  obtain ⟨i,rfl⟩ := (e q).2 x
  exact hq i

lemma respects_of_frame (M : Ab) (e : ∀ p, M ≃+ F.pt (Pt.map p u))
    (he : ∀ i, F.Mem u (fun p => e p i))
    (t : ∀ p, M →+ G.pt (Pt.map p u)) (ht : ∀ i, G.Mem u (fun p => t p i)) :
    respects F G u (fun p => (t p).comp (e p).symm.toAddMonoidHom) :=
  respects_of_cover he (fun p => (e p).surjective) (fun i => by simpa using ht i)

lemma repr_respects (l : F.FinLisse)
    (P : ∀ p, (F.pt p →+ G.pt p) → Prop)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u →
      ∀ f, respects F G u f → ∀ q, P (Pt.map q u) (f q)) :
    ∀ p f, P p f := by
  intro p
  obtain ⟨_,v,hv,⟨M,_,e,he⟩,p,rfl⟩ := l.frame_add p
  have aux : ∀ q (t : M →+ G.pt (Pt.map q v)),
      P (q.map v) (t.comp (e q).symm.toAddMonoidHom) :=
    (G.pull v).repr_group M _ (fun w hw t ht p =>
      h _ (S.comp hw hv) _ (respects_of_frame (F := F) (G := G) (u := w ≫ v)
        M (fun q => e (q.map w))
        (fun i => F.mem_pull (he i) w) t ht) p)
  intro f
  convert aux p (f.comp (e p).toAddMonoidHom) using 1
  ext; simp

namespace FinLisse

variable (l : F.FinLisse)

/-- Internal Hom out of a finite locally constant sheaf. -/
@[instance_reducible]
def maps (l : F.FinLisse) (G : Sh S X) : Sh S X where
  pt p := Ab.of (F.pt p →+ G.pt p)
  Mem u := respects F G u
  laws.zero_mem _ _ _ _ _ := G.zero_mem _
  laws.sub_mem a b _ v _ h := G.sub_mem (a v h) (b v h)
  laws.mem_pull := respects.pull
  laws.mem_local _ := respects_of_local
  laws.zero_local h p z := Pt.eventually_iff.mp (h.zero l p z)
  laws.repr_pull u := repr_respects (G := G.pull u) (l.pull u)

/-- The tautological evaluation pairing. -/
def evaluation (G : Sh S X) : (l.maps G).Pair F G where
  pt _ := AddMonoidHom.id _
  mem h e := h (𝟙 _) e

private lemma maps_framed (a : F.GroupFrame u) (b : G.GroupFrame u) :
    (l.maps G).Framed u := by
  obtain ⟨M,_,e,he⟩ := a
  obtain ⟨N,_,d,hd⟩ := b
  refine ⟨M →+ N,Finite.of_injective _ DFunLike.coe_injective,
    fun f p => ((d p).toAddMonoidHom.comp f).comp (e p).symm.toAddMonoidHom,
    fun f => respects_of_frame M e he (fun q => (d q).toAddMonoidHom.comp f)
      (fun i => hd (f i)),fun p => ?_⟩
  change Bijective fun f => ((d p).toAddMonoidHom.comp f).comp (e p).symm.toAddMonoidHom
  constructor
  · intro f g eq
    ext x
    simpa using DFunLike.congr_fun eq (e p x)
  · intro g
    exact ⟨(d p).symm.toAddMonoidHom.comp (g.comp (e p).toAddMonoidHom), by ext; simp⟩

lemma lisse_maps (h : G.FinLisse) : (l.maps G).FinLisse := by
  refine finLisse_iff.mpr fun p => ?_
  obtain ⟨_,u,hu,a,q,rfl⟩ := l.frame_add p
  obtain ⟨_,v,hv,b,t,rfl⟩ := (h.pull u).frame_add q
  exact ⟨_,_,S.comp hv hu,l.maps_framed (a.base v) b,t,rfl⟩

end FinLisse

variable {H : Sh S X}

def Pair.curry (b : H.Pair F G) (l : F.FinLisse) : H.Hom (l.maps G) where
  pt := b.pt
  mem h _ _ _ e := b.mem (H.mem_pull h _) e

def Hom.after (f : G.Hom H) (l : F.FinLisse) : (l.maps G).Hom (l.maps H) where
  pt p := show (F.pt p →+ G.pt p) →+ (F.pt p →+ H.pt p) from {
    toFun := (f.pt p).comp
    map_zero' := by ext; exact map_zero (f.pt p)
    map_add' _ _ := by ext; exact map_add (f.pt p) _ _ }
  mem h _ v _ e := f.mem (h v e)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
