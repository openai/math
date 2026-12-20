module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Laser

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Prism.Valid
open Laser

variable {P : Prism A} {r : ℝ} (g : P.Valid r)
include g

lemma edge (j s t) (h : Fleet.kept j s t) : (g.stencil a).has j s t := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact (g.facet j.1.2).edge j.2.1 i j.2.2

lemma sum (j s t) (h : Fleet.kept j s t) :
    P.D s + P.D t ⊆ P.Z j := by
  obtain ⟨i,rfl,rfl⟩ := h
  rintro _ ⟨p,hp,q,hq,rfl⟩
  change u j.1.1 (p+q) ∈ interior (P.screen j).D
  rw [u_add]
  have e := (g.facet j.1.2).exact_match j.2.1 i j.2.2
  have sub : interior ((P.F j.1.2).x i j.2.2).D + interior ((P.F j.1.2).y j.2.1 i).D
      ⊆ (P.screen j).D := Set.add_subset_iff.mpr fun _ hx _ hy =>
        (e _ (interior_subset hx) _ (interior_subset hy)).1
  exact interior_maximal sub isOpen_interior.add_right (Set.add_mem_add hp hq)

lemma agree (j s t) (h : Fleet.kept j s t) (p q)
    (hp : p ∈ P.D s) (hq : q ∈ P.D t) :
    P.slot_score s p + P.slot_score t q = P.out_score j (p+q) := by
  obtain ⟨i,rfl,rfl⟩ := h
  have e := (g.facet j.1.2).exact_match j.2.1 i j.2.2
    (u j.1.1 p) (interior_subset hp) (u j.1.1 q) (interior_subset hq)
  rw [← u_add] at e
  exact Prod.ext (ray_add j.1.1 _ _ _) (Prod.ext e.2.1 e.2.2)

/-- Bin score ties on a sum force a single bin by `Laser.trace`.
Then `select` on the underlying facets. -/
lemma gap (j s t) (h : (g.stencil a).has j s t) (nk : ¬ Fleet.kept j s t)
    (p) (hp : p ∈ closure (P.D s)) (q) (hq : q ∈ closure (P.D t))
    (hz : p+q ∈ closure (P.Z j)) :
    Tone.Up (P.slot_score s p + P.slot_score t q - P.out_score j (p+q)) := by
  have hx : u s.1.1 p ∈ (P.bulb s).D := home _ (g.bulb_good _) hp
  have hy : u t.1.1 q ∈ (P.bulb t).D := home _ (g.bulb_good _) hq
  have hc : u j.1.1 (p+q) ∈ (P.screen j).D := home _ (g.gz _).toGood hz
  rcases s with ⟨⟨i,x⟩,⟨l,b⟩|_⟩
  case inr => exact False.elim h
  rcases t with ⟨⟨i',y⟩,_ | ⟨n,l'⟩⟩
  · exact False.elim h
  rcases j with ⟨⟨k,z⟩,n',b'⟩
  obtain ⟨fx,fy⟩ := g.chi x y z l b n l' n' b' h
  dsimp only [slot_score,out_score,score,Tone.Up,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  rw [fx,fy]
  simp only [sub_nonpos,sub_eq_zero,sub_pos]
  intro e
  have gx := (g.facet x).gx l b
  have gy := (g.facet y).gy n l'
  rw [fx] at gx
  rw [fy] at gy
  obtain ⟨ix,iy⟩ := Laser.trace (i := i) (j := i') (k := k) (p := p) (q := q)
    g.tint gx gy ((g.facet z).gz n' b') hx hy hc e
  subst i
  subst i'
  refine ⟨ray_add k _ _ _,?_⟩
  change u k (p+q) ∈ _ at hc
  rw [u_add] at hc ⊢
  intro hs
  obtain ⟨s0,s1⟩ := g.select x y z l b n l' n' b' h _ hx _ hy hc hs
  refine ⟨s0,lt_of_not_ge fun ht => nk ?_⟩
  obtain ⟨ex,ey,el,en,eb⟩ := s1 ht
  subst x
  subst y
  cases el
  cases en
  cases eb
  exact ⟨_,rfl,rfl⟩

lemma scores : Nonempty (g.stencil a).Scores :=
  Stencil.tunes (fun s => compact_zone _ (g.bulb_good s)) P.slot_score P.out_score
    (fun s => score_cont _ _ _ (g.bulb_good s))
    (fun j => score_cont _ _ _ (g.gz j).toGood) g.agree g.gap

end Prism.Valid
end OAI.NumberTheory.EllipticRank.Apex
