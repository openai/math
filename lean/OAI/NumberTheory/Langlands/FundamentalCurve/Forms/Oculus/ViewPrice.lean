module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ViewTrust
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Oculus.ViewReals
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Budget
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Valuative
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Access

/-!
# Descending payment witnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


namespace Oculus

lemma sees_finite {t : Set R} (ht : t.Finite) :
    ∀ᶠ v in views R, t ⊆ Set.range v.f := by
  let := ht.fintype
  exact reflect_subset _ (mk_le_aleph0.trans aleph0_le_continuum)

lemma sees_trop (D : Trop k R) :
    ∀ᶠ v in views R, ∃ E, Trop.map v.f.hom E = D := by
  obtain ⟨t,ht,h⟩ := D.finite_supp
  filter_upwards [sees_finite ht] with v hv
  exact h v.f.hom hv

variable [Points k]

lemma sees_phi [Points.AccessAPI k] (p : Phi R) :
    ∀ᶠ v in views R, ∃ q, Phi.map v.f q = p := by
  obtain ⟨t,ht,h⟩ := p.finite_supp
  filter_upwards [sees_finite ht] with v hv
  exact h _ v.inj hv

/-- Lifted budget and arrow. -/
structure Plan (v : Oculus R) (b : Budget S) (g : S ⟶ R) where
  T : CommAlgCat.{0} k
  b' : Budget T
  g' : T ⟶ v.A
  f : T ⟶ S
  comm : g' ≫ v.f = f ≫ g
  eq : b'.map f = b

open Budget
variable {v : Oculus R} {b : Budget S} {g : S ⟶ R}

lemma Plan.entry (s : v.Plan b g) {x t} (h : (x,t) ∈ b.cost.entries) :
    ∃ y, (y,t) ∈ s.b'.cost.entries ∧ v.f (s.g' y) = g x := by
  rw [← s.eq] at h
  change (x,t) ∈ Cost.push s.f '' s.b'.cost.entries at h
  obtain ⟨⟨y,t⟩,hy,e⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨y,hy,ConcreteCategory.congr_hom s.comm y⟩

lemma sees_charges {D t} (h : Charges b.cost.entries g D t) :
    ∀ᶠ v in views R, ∀ s : v.Plan b g,
      ∃ E, Trop.map v.f.hom E = D ∧ Charges s.b'.cost.entries s.g' E t := by
  induction h with
  | @pair a c p ha hc hu n hn x hx e =>
    filter_upwards [sees_unit hu,sees_unit hx,sees x]
    rintro v hu hx ⟨z,rfl⟩ s
    obtain ⟨a',ha',ea⟩ := s.entry ha
    obtain ⟨c',hc',ec⟩ := s.entry hc
    exact ⟨_,Trop.map_pair ..,.pair ha' hc' (hu _ ec) hn (hx _ rfl)
      (v.inj (by rw [map_mul,map_pow,ea,ec,e]))⟩
  | @nonpos D t h ht =>
    filter_upwards [sees_trop D]
    rintro v ⟨E,rfl⟩ s
    exact ⟨E,rfl,.nonpos ((Trop.map_le_map_iff (f := v.f.hom) v.inj).mp (by rwa [map_zero])) ht⟩
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with v hv iv s
    obtain ⟨D,rfl,hD⟩ := hv s
    obtain ⟨E,rfl,hE⟩ := iv s
    exact ⟨_,map_add ..,.add hD hE⟩
  | smul _ hn ih =>
    filter_upwards [ih] with v hv s
    obtain ⟨D,rfl,hD⟩ := hv s
    exact ⟨_,map_smul ..,.smul hD hn⟩

lemma Plan.cost_bound (s : v.Plan b g) : s.b'.cost.bound = b.cost.bound :=
  congrArg (fun x : Budget S => x.cost.bound) s.eq

lemma sees_covers {D t} (h : b.cost.Covers g D t) :
    ∀ᶠ v in views R, ∀ (s : v.Plan b g) (E), Trop.map v.f.hom E = D →
      s.b'.cost.Covers s.g' E t := by
  filter_upwards [sees_charges h.2] with v hv s E e
  obtain ⟨T,e',hT⟩ := hv s
  exact ⟨h.1,by rw [s.cost_bound,Trop.map_injective v.inj (e.trans e'.symm)]; exact hT⟩

lemma sees_power {x t} (h : Power b.cost g x t) :
    ∀ᶠ v in views R, ∀ (s : v.Plan b g) (y), v.f y = x → Power s.b'.cost s.g' y t := by
  obtain ⟨a,c,p,n,ha,hc,u,hn,e,hp⟩ := h
  filter_upwards [sees_unit u]
  rintro v hu s y rfl
  obtain ⟨a',ha',ea⟩ := s.entry ha
  obtain ⟨c',hc',ec⟩ := s.entry hc
  exact ⟨_,_,p,n,ha',hc',hu _ ec,hn,v.inj (by rw [map_mul,map_pow,ea,ec,e]),
    by rwa [s.cost_bound]⟩

variable {d : Deco R} {n : ℕ} {a : BillAtom k n} {p : Phi R} {t : ℝ} {r : Rooted d}

@[implicit_reducible] def Plan.mer (s : v.Plan b g) (w : r.Lift v) :
    w.merView.Plan b (g ≫ d.mer) where
  T := s.T
  b' := s.b'
  g' := s.g' ≫ w.dec.mer
  f := s.f
  comm := by
    change (s.g' ≫ _) ≫ w.hom.merMap = _
    rw [Category.assoc, w.hom.mer_merMap, ← Category.assoc, s.comm, Category.assoc]
  eq := s.eq

variable [Points.AccessAPI k]

lemma sees_unit_cost (h : UnitCost b.cost a g p t) :
    ∀ᶠ v in views R, ∀ (s : v.Plan b g) (q), Phi.map v.f q = p →
      UnitCost s.b'.cost a s.g' q t := by
  obtain ⟨x,hx,he,h⟩ := h
  obtain ⟨_,ht,_,hu,J⟩ := hx.finite_supp
  filter_upwards [countably fun i => sees_unit (h i).1,
    countably fun i => sees_power (h i).2, sees_finite ht, sees_finite hu]
  rintro v I H ht hu s q rfl
  obtain ⟨q',y,hy,eq,rfl⟩ := J (𝟙 _) v.f v.f (by simp) v.inj v.inj ht hu
  rw [Phi.map_injective v.inj eq] at hy
  exact ⟨y,hy,v.inj (by rw [map_one]; exact he),
    fun i => ⟨I i _ rfl, H i s _ rfl⟩⟩

variable (r)

lemma sees_coord_cost (h : CoordCost b.cost a g d p t) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (s : v.Plan b g) (q), Phi.map v.f q = p →
      CoordCost s.b'.cost a s.g' w.dec q t := by
  obtain ⟨x,hx,I⟩ := h.cov
  obtain ⟨_,ht,_,hu,J⟩ := hx.finite_supp
  filter_upwards [when (fun e => sees_unit_cost (h.unitCost e)),
    sees_finite ht, r.mer_event (sees_finite hu), r.mer_event (sees_covers I)]
  rintro v hv ht hu H w s q rfl
  refine ⟨?_,fun h => hv ?_ s q rfl⟩
  · obtain ⟨q',y,hy,eq,rfl⟩ := J w.dec.mer v.f w.merView.f w.hom.mer_merMap
      v.inj w.merView.inj ht (hu w)
    rw [Phi.map_injective v.inj eq] at hy
    exact ⟨y,hy,H w (s.mer w) _ (Trop.map_of_tuple ..)⟩
  · exact (congrArg Deco.unitBills w.push).mp h

lemma sees_allows (h : b.Allows g d t p) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (s : v.Plan b g) (q), Phi.map v.f q = p →
      s.b'.Allows s.g' w.dec t q := by
  obtain ⟨n,a,z,m,p',ha,hz,hm,hp,rfl⟩ := h
  filter_upwards [sees_phi p',sees_lcq z,sees_coord_cost r hp]
  rintro v ⟨q',rfl⟩ ⟨y,rfl⟩ H w s q eq
  rw [← s.eq] at ha hz
  rw [v.norm_lcq] at hz
  exact ⟨n,a,y,m,q',ha,hz,hm,H w s q' rfl,Phi.map_injective v.inj
    (by rw [Phi.map_lcq_smul,map_smul]; exact eq)⟩

lemma sees_short (h : Short (b.Allows g d t) n p) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (s : v.Plan b g),
      ∃ q, Phi.map v.f q = p ∧ Short (s.b'.Allows s.g' w.dec t) n q := by
  induction h with
  | zero => exact Eventually.of_forall fun _ _ _ => ⟨_,map_zero _,.zero⟩
  | @of x h =>
    filter_upwards [sees_phi x,sees_allows r h]
    rintro v ⟨y,rfl⟩ H w s
    exact ⟨_,rfl,.of (H w s y rfl)⟩
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with v H I w s
    obtain ⟨_,rfl,h⟩ := H w s
    obtain ⟨_,rfl,i⟩ := I w s
    exact ⟨_,map_add ..,.add h i⟩

lemma sees_pays (h : b.Pays g d p t) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (s : v.Plan b g) (q), Phi.map v.f q = p →
      s.b'.Pays s.g' w.dec q t := by
  filter_upwards [sees_short r h.2]
  rintro v H w s q rfl
  obtain ⟨z,e,J⟩ := H w s
  have l : s.b'.length = b.length := congrArg length s.eq
  exact ⟨h.1,by rw [l,← Phi.map_injective v.inj e]; exact J⟩

end Oculus
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
