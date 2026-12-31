module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Polish
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Penny

/-!
# Room in the bank

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Scale

variable {I : ℕ → Type}
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Fabric Scale Filter
variable {S : Finset (Place ℚ)} {aux : Place ℚ → Place ℚ} {x y : ℕ}
  {R : Type} [Ring R] {F : Fabric R (HD I K)} {b : Dust F} {E : Set (HD I K)}
  {J : Type} [Fintype J] {r : HD I K}

variable {A B : HB I} {D s : HD I K}

/-- Enough clearance at tests of depth A,B, from bank D to final twist s. -/
structure Room (b : Dust F) (E : Set (HD I K)) (S : Finset (Place ℚ))
    (aux : Place ℚ → Place ℚ) (x y : ℕ) (A B : HB I) (D r s : HD I K) : Prop where
  switch (v) (hv : v ∈ S) : b.X.Guard (insert (pun x v A) E) (pun y v B)
  mon {h} (hd : Den h) : (b.fog h.intReal).Monic E ((D+r)-s)
  total {h} (hd : Den h) : (b.fog h.intReal).Guard (insert ((D+r)-s) E) (badge S x A)
  sep {h} (hd : Den h) (v) (hv : v ∈ S) (w) (hw : w ∈ S) (hne : v ≠ w) :
    (b.fog h.intReal).Waive (insert (pun x v A) E) (pun x w A)
  refund {h} (hd : Den h) (v) (hv : v ∈ S) (u) (l : Branch aux x y A B D v u) :
    (b.fog h.intReal).Waive (insert (pun x v A) E) ((u+r)-(D+r))

lemma Branch.fees {v u} (l : Branch aux x y A B D v u)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (nn : 0 ≤ D) :
    D ≤ u ∧ perch x aux v A ≤ u ∧ perch y aux v B ≤ u := by
  obtain ⟨_,_,p,q,rfl⟩ := l
  have xp := pun_mono (K:=K) (x:=x) (v:=aux v) p
  have yq := pun_mono (K:=K) (x:=y) (v:=aux v) q

  have x0 := (perch_nonneg ha).trans xp
  have y0 := (perch_nonneg hb).trans yq
  exact ⟨(le_add_of_nonneg_right x0).trans (le_add_of_nonneg_right y0),
    xp.trans ((le_add_of_nonneg_left nn).trans (le_add_of_nonneg_right y0)),
    yq.trans (le_add_of_nonneg_left (add_nonneg nn x0))⟩


lemma Room.kill {ok : b.Good E}
    {M : J → Op b.X b.X E r} {nx : Needle b.X S aux x} {ny : J → Needle b.X S aux y}
    (pat : Patched ok M nx ny D A B)
    (room : Room b E S aux x y A B D r s)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (nn : 0 ≤ D) (r0 : 0 ≤ r)
    (cold : ∀ h, Den h → ((b.fog (h.intReal * topCut)).slot E s).Van 0)
    {z : b.X.slot E 0} {w : J → b.X.slot E 0}
    (px : ∀ v ∈ S, ∀ h : 0 ≤ perch x aux v A,
      (b.X.cut E (pun x v A) _).f ((b.X.up E h).f z) =
      (b.X.cut E (pun x v A) _).f (b.X.castZ E _ (nx.pivot v A)).val)
    (py : ∀ j, ∀ v ∈ S, ∀ h : 0 ≤ perch y aux v B,
      (b.X.cut E (pun y v B) _).f ((b.X.up E h).f (w j)) =
      (b.X.cut E (pun y v B) _).f (b.X.castZ E _ ((ny j).pivot v B)).val)
    {st : s ≤ D+r} {pt : 0 ≤ D+r} {qt : 0+r ≤ D+r}
    {L}
    (l : Lien (b.X.up E st) ((b.X.up E pt).f z - ∑ j, ((M j).map qt).f (w j)) L) :
    L = 0 := by
  obtain ⟨d,hd,g,great⟩ := pat

  let test (c t : HD I K) := ∃ v ∈ S, c = pun x v A ∧
    ∃ u, t = u+r ∧ Branch aux x y A B D v u ∧
      Patch ok M d g (u+r) (pun x v A) (nx.pivot v A) (fun j => (ny j).pivot v B)
  have cut0 (v : Place ℚ) : 0 ≤ (pun x v A : HD I K) :=
    pun_nonneg (zero_le_one.trans ha)
  have p : Parallax (b.fog d.intReal) E s (D+r) test := by
    apply parallax (q:=S) (m:=fun v => pun x v A) st (room.mon hd) (fun v _ => cut0 v) (room.sep hd)
    · rw [sum_pun]
      exact room.total hd
    · intro v hv
      obtain ⟨u,f,t⟩ := great v hv
      exact ⟨u+r, ⟨v,hv,rfl,u,rfl,f,t⟩, add_le_add_left (f.fees ha hb nn).1 r,
        room.refund hd v hv u f⟩
  refine Lien.clear ok l hd (cold d hd) p (g:=(F.castZ E _ g).val) (F.castZ E _ g).property.2 ?_
  rintro _ _ ⟨v,hv,rfl,u,rfl,f,t⟩ h
  have fees := f.fees ha hb nn
  exact t.see h (cut0 _) (perch_nonneg ha) (perch_nonneg hb)
    (fees.2.1.trans (le_add_of_nonneg_right r0)) (add_le_add_left fees.2.2 r)
    (px v hv _) (fun j => cut_eq_guard (room.switch v hv) (py j v hv _)) pt qt

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
