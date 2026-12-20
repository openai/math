module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Cells
public import OAI.NumberTheory.EllipticRank.ANG.Shade
public import OAI.NumberTheory.RankCircuits.W.Tag
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.World
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

variable {T : SKU K A} {r : ℝ} {d : Desk P α} {d' : Desk P β}

lemma SKU.TrueOn.carry [WAPI] [IsGalois ℚ K] {x : α → A → ℤ} {y : β → A → ℤ}
    (h : T.TrueOn r d x) (j : d.Carries x d' y) :
    T.TrueOn r d' y :=
  fun v c m F b i => World.TagRules.carries_tag ((j.comp c.form) v)
    (F.slab_cell b) (slab_positive F Set.Subset.rfl).hBd (h v c m F b i)

lemma Haze.carry {x : α → ℤ} {y : β → ℤ}
    (h : Haze a k d x) (j : d.Carries x d' y) :
    Haze a k d' y :=
  fun v U c b g => (j v).zero (frame a) U c b Int.cast (h v U c b g)

variable {x s : α → A → ℤ} {y t : β → A → ℤ}

lemma Lit.carry [WAPI] [IsGalois ℚ K]
    (h : Lit a k T r d x) (j : d.Carries x d' y) :
    Lit a k T r d' y :=
  ⟨h.1.carry j, fun i => (h.2 i).carry (j.comp fun _f => _f i)⟩

omit [NumberField K] in
lemma SKU.In.mono {c : Stripe K A} {b : Band} {r'} (h : In c r b) (e : r' ≤ r) :
    In c r' b :=
  ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) c.band.pos.le).trans_lt h.1,h.2⟩

lemma Lit.mono {r'} (h : Lit a k T r d x) (e : r ≤ r') :
    Lit a k T r' d x :=
  ⟨fun v c m F b i => h.1 v c m F b (i.mono e), h.2⟩

lemma Lit.wash [PrismAPI] [IsGalois ℚ K]
    (h : Lit a k T r d x) : Wash a k T r d x 0 := by
  refine ⟨h.2,?_⟩
  intro v c m b i U cell u
  have p := (h.1 v c m (frame a) b i).subcell ((frame a).slab_cell _) cell u
  rw [add_zero]
  exact ⟨fun _ => p, fun _ => p⟩

namespace Wash

lemma mono {r'} (h : Wash a k T r d x s) (e : r ≤ r') :
    Wash a k T r' d x s :=
  ⟨h.haze,fun v c m b i => h.dyed v c m b (i.mono e)⟩

lemma carry [WAPI] [IsGalois ℚ K]
    (h : Wash a k T r d x s)
    (j : d.Carries (fun u => (x u,s u)) d' (fun u => (y u,t u))) :
    Wash a k T r d' y t := by
  refine ⟨fun i => (h.haze i).carry (j.comp fun z => z.1 i),?_⟩
  intro v c m b i U cell u
  obtain ⟨p,q⟩ := h.dyed v c m b i U cell u
  have hb := (slab_positive (frame a) u).hBd
  exact ⟨fun g => World.TagRules.carries_tag ((j.comp (fun z => c.form (z.1 + z.2))) v)
    cell hb (p g),fun g => World.TagRules.carries_tag ((j.comp (fun z => c.form z.1)) v)
    cell hb (q g)⟩

lemma lit (h : Wash a k T r d x s) (j : d.Vanish s) :
    Lit a k T r d x := by
  refine ⟨?_, h.haze⟩
  intro v c m F b i
  apply tag_slab _ (frame a)
  apply or_cone ((frame a).slab_cell b) k (slab_away _ _)
    (fun U => (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x))
  · exact fun _ _ _ _ h => tag_cut _ (frame a) h
  · intro U u cell f mf pos
    exact (h.dyed v c m b i U cell u).2 fun q n mem =>
      (pos q n).not_ge (Sector.facets_le mem f mf)
  · intro U u cell mem
    have tag := (h.dyed v c m b i U cell u).1 fun q n => interior_subset (mem q n)
    have e : c.form ∘ (x+s) = c.form ∘ x + c.form ∘ s := funext fun u => map_add _ _ _
    have z : (d.world v).M.oe (frame a) U ((d.world v).signal (c.form ∘ s)) = 0 := by
      let B := Module.Free.chooseBasis ℤ (𝓞 K)
      apply Over.ext B
      intro l
      rw [Model.coord_oe,World.coord_signal,map_zero]
      exact j v (frame a) U cell (slab_positive (frame a) u)
        (fun y => (B.repr (c.form y) l : Ainf v.1))
    rwa [e,World.Tag,map_add,map_add,z,add_zero] at tag

end Wash

lemma Haze.sub {x y : α → ℤ} (h : Haze a k d x) (j : Haze a k d y) :
    Haze a k d (x - y) := by
  intro v U c b g
  rw [show (fun u => ((x - y) u : Ainf v.1)) = (fun u => (x u : Ainf v.1)) - (fun u => (y u : Ainf v.1))
    from funext fun _ => Int.cast_sub .., map_sub, h v U c b g, j v U c b g, sub_self]

lemma Haze.zero : Haze a k d 0 := by
  intro v U c b g
  rw [show (fun u => ((0 : α → ℤ) u : Ainf v.1)) = 0 from funext fun _ => Int.cast_zero,map_zero]

namespace Wash

variable {y t : α → A → ℤ}

lemma sub (h : Wash a k T r d x s) (j : Wash a k T r d y t) :
    Wash a k T r d (x-y) (s-t) := by
  refine ⟨fun i => (h.haze i).sub (j.haze i),?_⟩
  intro v c m b i U cell u
  obtain ⟨p,q⟩ := h.dyed v c m b i U cell u
  obtain ⟨p',q'⟩ := j.dyed v c m b i U cell u
  have e (x y : α → A → ℤ) : c.form ∘ (x-y) = c.form ∘ x - c.form ∘ y :=
    funext fun _ => map_sub _ _ _
  rw [sub_add_sub_comm, e,e]
  exact ⟨fun g => (p g).sub (p' g),fun g => (q g).sub (q' g)⟩

lemma zero : Wash a k T r d 0 0 := by
  refine ⟨fun i => Haze.zero,?_⟩
  intro v c m b i U cell u
  rw [add_zero, show c.form ∘ (0 : α → A → ℤ) = 0 from funext fun _ => map_zero _]
  simp [World.Tag]

lemma neg (h : Wash a k T r d x s) :
    Wash a k T r d (-x) (-s) := by
  simpa using zero.sub h

lemma add (h : Wash a k T r d x s) (j : Wash a k T r d y t) :
    Wash a k T r d (x+y) (s+t) := by
  simpa using h.sub j.neg

end Wash

open LEX

lemma tint_lit [WAPI] {E : Studio ι} [IsGalois ℚ E.K]
    {T : SKU E.K A} {c : E.lex.Chart} {f : E.Ω → α} {g : E.Ω → β} {d : DeskTheory.Proof.Station E.C α}
    (h : c.Tints f g d)
    (x : α → A → ℤ) (s : β → A → ℤ)
    (j : Wash E.a k T r c.gallery (x ∘ f ∘ c.emb) (s ∘ g ∘ c.emb)) :
    Lit E.a k T r (E.kit.box d) x := by
  obtain ⟨u,p,q,n⟩ := h
  have w : Wash E.a k T r (E.kit.box u) (fun b => x b.val.1) (fun b => s b.val.2) :=
    j.carry (p.comp fun b => (x b.val.1, s b.val.2))
  exact (w.lit (fun v F U c b l => q v F U c b (l ∘ s))).carry (n.comp x)

end OAI.NumberTheory.EllipticRank.ANG
