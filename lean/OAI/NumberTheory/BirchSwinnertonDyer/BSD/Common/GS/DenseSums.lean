module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat

/-!
# Dimension drop on simple groups
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open TopologicalSpace Order

namespace GS

variable {K : Type} [Field K] (G : GS K)

/-- Every infinite subgroup is dense. -/
def Thin : Prop := ∀ H : AddSubgroup (G.pts K), Infinite H →
  Dense (G.space.support '' (H : Set (G.pts K)))

def rk (p : G.scheme.left) := (height p).toNat + 1

abbrev zariski (s : Set (G.pts K)) : Set G.scheme.left :=
  closure (G.space.support '' s)

/-- In the finite type setting below: dimension of closure, plus one (zero for empty). -/
def degreeOfSet (s : Set (G.pts K)) : ℕ := sSup (G.rk '' G.zariski s)


variable [G.FiniteType]

lemma height_le_dim (p : G.scheme.left) : height p ≤ G.dim := by
  have := height_le_krullDim p
  have ne : Nonempty G.space.scheme.left := G.field_nonempty
  rw [← Dimension.points,G.space.tdim_eq, ← WithBot.coe_natCast] at this
  exact WithBot.coe_le_coe.mp this

lemma rk_le (p : G.scheme.left) : G.rk p ≤ G.dim + 1 :=
  Nat.add_le_add_right (_root_.ENat.toNat_le_of_le_natCast (G.height_le_dim p)) _

lemma rk_strictMono : StrictMono G.rk := by
  have e (p) : height p ≠ ⊤ := ((G.height_le_dim p).trans_lt (by simp)).ne
  intro p q h
  have := height_add_one_le h
  rw [← _root_.ENat.natCast_toNat (e p), ← _root_.ENat.natCast_toNat (e q)] at this
  exact Nat.succ_lt_succ (Nat.lt_of_succ_le (by exact_mod_cast this))


variable {s t : Set (G.pts K)}

lemma rk_bound (s : Set (G.pts K)) : G.dim + 1 ∈ upperBounds (G.rk '' G.zariski s) := by
  rintro _ ⟨p,_,rfl⟩; exact G.rk_le p

lemma degreeOfSet_le (s : Set (G.pts K)) : G.degreeOfSet s ≤ G.dim + 1 :=
  csSup_le' (G.rk_bound s)

lemma le_degreeOfSet {p : G.scheme.left} (h : p ∈ G.zariski s) :
    G.rk p ≤ G.degreeOfSet s :=
  le_csSup ⟨_,G.rk_bound s⟩ ⟨_,h,rfl⟩

lemma degreeOfSet_pos (h : s.Nonempty) : 0 < G.degreeOfSet s :=
  let ⟨_,hx⟩ := h
  (Nat.succ_pos _).trans_le (G.le_degreeOfSet (subset_closure ⟨_,hx,rfl⟩))

lemma degreeOfSet_mono : Monotone G.degreeOfSet :=
  fun _ _ h => csSup_le' (by
    rintro _ ⟨_,hx,rfl⟩
    exact G.le_degreeOfSet (closure_mono (Set.image_mono h) hx))

private def peaks (s : Set (G.pts K)) : Set G.scheme.left :=
  {p ∈ G.zariski s | G.degreeOfSet s ≤ G.rk p}

private lemma peaks_nonempty (h : 0 < G.degreeOfSet s) : (peaks G s).Nonempty := by
  have hn : (G.rk '' G.zariski s).Nonempty := by
    by_contra! he
    simp [degreeOfSet,he] at h
  obtain ⟨p,hp,e⟩ := Nat.sSup_mem hn ⟨_,G.rk_bound _⟩
  exact ⟨p,hp,e.ge⟩


private lemma peaks_finite (s : Set (G.pts K)) : (peaks G s).Finite := by
  have : AlgebraicGeometry.IsNoetherian G.scheme.left := by
    have := LocallyOfFiniteType.isLocallyNoetherian G.scheme.hom
    have := QuasiCompact.compactSpace_of_compactSpace G.scheme.hom
    exact ⟨⟩
  obtain ⟨D,hf,hc,hi,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (show IsClosed (G.zariski s) from isClosed_closure)
  choose x hx using fun d : D => QuasiSober.sober (hi _ d.property) (hc _ d.property)
  have := hf.fintype
  refine (Set.finite_range x).subset ?_
  rintro p ⟨hp,r⟩
  rw [e] at hp
  obtain ⟨d,hd,hp⟩ := hp
  let i : D := ⟨d,hd⟩
  refine ⟨i, ?_⟩
  have hx' : x i ∈ G.zariski s := by rw [e]; exact ⟨d,hd,(hx i).mem⟩
  by_contra ne
  exact (G.rk_strictMono (Dimension.lt ((hx i).specializes hp) (Ne.symm ne))).not_ge
    ((G.le_degreeOfSet hx').trans r)


omit [G.FiniteType] in
private lemma shift_mem (y : G.pts K) (h : ∀ x ∈ s, x+y ∈ t) {p} (hp : p ∈ G.zariski s) :
    (G.translate y).scheme.left p ∈ G.zariski t := by
  refine closure_minimal ?_ (isClosed_closure.preimage (G.translate y).scheme.left.continuous) hp
  rintro _ ⟨x,hx,rfl⟩
  rw [Set.mem_preimage,G.translate_scheme]
  exact subset_closure ⟨_,h x hx,rfl⟩

omit [G.FiniteType] in
private lemma rk_shift (y : G.pts K) (p : G.scheme.left) :
    G.rk ((G.translate y).scheme.left p) = G.rk p := by
  unfold rk
  rw [← Dimension.height_finite]

omit [G.FiniteType] in
private lemma translate_add_apply (x y : G.pts K) (p : G.scheme.left) :
    (G.translate (x+y)).scheme.left p =
      (G.translate y).scheme.left ((G.translate x).scheme.left p) := by
  rw [translate_add, Sch.scheme_comp]
  rfl

omit [G.FiniteType] in
private lemma translate_zero_apply (p : G.scheme.left) :
    (G.translate 0).scheme.left p = p := by rw [translate_zero,Sch.scheme_id]; rfl

private def stabilizerPt (p : G.scheme.left) : AddSubgroup (G.pts K) where
  carrier := {x | (G.translate x).scheme.left p = p}
  zero_mem' := translate_zero_apply ..
  add_mem' := by
    simp only [_root_.Set.mem_ofPred,translate_add_apply]
    intro _ _ hx hy; rw [hx,hy]
  neg_mem' := by
    simp only [_root_.Set.mem_ofPred]
    intro x hx
    conv_lhs => arg 2; rw [← hx]
    rw [← translate_add_apply,add_neg_cancel,translate_zero_apply]


variable [IsAlgClosed K]

private lemma stabilizerPt_finite (h : G.Thin)
    (p : G.scheme.left) (hs : G.zariski s ≠ Set.univ) (hp : p ∈ G.zariski s) :
    (stabilizerPt G p : Set (G.pts K)).Finite := by
  by_contra hn
  obtain ⟨y,hy⟩ := G.space.exists_support_specializes p
  change G.pts K at y
  let H := stabilizerPt G p
  have d := h H (Set.infinite_coe_iff.mpr hn)
  let f := (G.translate y).scheme.left
  have cl : IsClosed (G.zariski s) := isClosed_closure
  apply hs
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨q,rfl⟩ := (G.translate y).scheme.left.surjective q
  apply closure_minimal _ (cl.preimage f.continuous) (d q)
  rintro _ ⟨x,hx,rfl⟩
  change (G.translate x).scheme.left p = p at hx
  have a := hy.map (G.translate x).scheme.left.continuous
  rw [hx,G.translate_scheme,add_comm y] at a
  rw [Set.mem_preimage]
  unfold f
  rw [G.translate_scheme]
  exact a.mem_closed cl hp


private lemma finite_transport (h : G.Thin) (hs : G.zariski s ≠ Set.univ)
    (p q : G.scheme.left) (hq : q ∈ G.zariski s) :
    Set.Finite {x | (G.translate x).scheme.left p = q} := by
  rcases Set.eq_empty_or_nonempty {x | (G.translate x).scheme.left p = q} with e|⟨y,hy⟩
  · rw [e]; exact Set.finite_empty
  refine ((G.stabilizerPt_finite h q hs hq).image (y + ·)).subset ?_
  intro x hx
  refine ⟨-y+x,?_,by simp⟩
  change (G.translate _).scheme.left _ = _
  change _ = q at hy
  conv_lhs => rw [← hy]
  rw [← translate_add_apply, add_neg_cancel_left]
  exact hx

lemma finite_shifts (h : G.Thin) (hs : s.Nonempty) (ht : G.zariski t ≠ Set.univ)
    (e : G.degreeOfSet t ≤ G.degreeOfSet s) :
    Set.Finite {y | G.degreeOfSet s ≤ G.degreeOfSet {x ∈ s | x+y ∈ t}} := by
  refine ((G.peaks_finite s).biUnion (fun p _ => (G.peaks_finite t).biUnion fun q hq =>
    G.finite_transport h ht p q hq.1)).subset ?_
  intro y hy
  obtain ⟨p,hp,r⟩ := G.peaks_nonempty ((G.degreeOfSet_pos hs).trans_le hy)
  replace r := le_trans hy r
  exact Set.mem_iUnion₂.mpr ⟨p,⟨closure_mono (Set.image_mono (fun _ hx => hx.1)) hp,r⟩,
    Set.mem_iUnion₂.mpr ⟨_, ⟨G.shift_mem y (fun _ hx => hx.2) hp, by rw [rk_shift]; exact e.trans r⟩,rfl⟩⟩


lemma dense_sums {A : Type*} (f : A → G.pts K)
    (h : G.Thin) (hf : (Set.range f).Infinite) :
    ∃ n : ℕ, 0 < n ∧ Dense
      (G.space.support '' (Set.range (fun x : Fin n → A => (∑ i, f (x i) : G.pts K)))) := by
  let S (n : ℕ) := Set.range (fun x : Fin n → A => ∑ i, f (x i))
  let d n := G.degreeOfSet (S n)
  obtain ⟨_,x,_⟩ := hf.nonempty
  have b : BddAbove (Set.range d) := ⟨G.dim+1,by rintro _ ⟨_,rfl⟩; exact G.degreeOfSet_le _⟩
  obtain ⟨n,hn⟩ := Nat.sSup_mem (Set.range_nonempty _) b
  have he : d (n+1) ≤ d n := hn.symm ▸ le_csSup b (Set.mem_range_self _)
  refine ⟨n+1,Nat.succ_pos _,dense_iff_closure_eq.mpr ?_⟩
  change G.zariski (S (n+1)) = _
  by_contra hn
  apply hf
  have hs : (S n).Nonempty := ⟨_,fun _ => x,rfl⟩
  refine (G.finite_shifts h hs hn he).subset ?_
  rintro _ ⟨y,rfl⟩
  apply G.degreeOfSet_mono
  intro z hz
  refine ⟨hz,?_⟩
  obtain ⟨v,rfl⟩ := hz
  exact ⟨Fin.cons y v, by simp [Fin.sum_univ_succ,add_comm]⟩

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
