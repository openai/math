module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cells

/-!
# Separate off the top rank of a resolution
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory Dia

section

variable {A B : Type} [Category A] [Category B] (F : A ⥤ B) [F.Full] [F.Faithful]

omit [F.Faithful] in
private lemma dmat_full {I J : Type} {s : I → ℤ} {t : J → ℤ} (X : I → A) (Y : J → A)
    {m : DMat (F.obj ∘ X) (F.obj ∘ Y)} {d : ℤ} (h : m.Deg s t d) :
    ∃ n : DMat X Y, n.Deg s t d ∧ n.map F = m := by
  refine ⟨fun i => (m i).map fun e => ⟨e.1,F.preimage e.2⟩,
    fun i => (h i).map (fun _ v => v), ?_⟩
  funext i
  simp [DMat.map]

private lemma dia_full {T U : Dia A} (f : T.map F ⟶ᵈ U.map F) :
    ∃ g : T ⟶ᵈ U, g.map F = f := by
  obtain ⟨n,p,h⟩ := dmat_full F T.X U.X f.deg
  exact ⟨.mk₀ n p (DMat.map_injective F (by dsimp only; rw [DMat.map_seq,DMat.map_seq,h];exact f.closed₀)),
    Hom.ext h⟩

private lemma dia_lift (D : Dia B) (h : ∀ i, ∃ a, F.obj a = D.X i) :
    ∃ T : Dia A, T.map F = D := by
  choose X e using h
  rcases D with ⟨I,Z,δ,p,w⟩
  dsimp only at X e
  obtain rfl : (F.obj ∘ X) = Z := funext e
  obtain ⟨n,q,rfl⟩ := dmat_full F X X p
  exact ⟨⟨I,X,n,q,DMat.map_injective F (by dsimp only; rw [DMat.map_seq]; exact w)⟩,rfl⟩

open DMat in
private lemma dia_factor {S D E Y : Dia A} {i : E ⟶ᵈ D} {p : D ⟶ᵈ Y}
    (h : SES i p) (f : S ⟶ᵈ D) (z : f.mat ≫ₘ p.mat = 0) :
    ∃ g : S ⟶ᵈ E, g ≫ᵈ i = f := by
  obtain ⟨r,s,u,_,ir,_,k⟩ := h.split
  have e : (f.mat ≫ₘ r) ≫ₘ i.mat = f.mat := by
    have e := congrArg (fun x => f.mat ≫ₘ x) k
    simpa [after z] using e
  refine ⟨.mk₀ _ (f.deg.seq u) ?_, Hom.ext e⟩
  have b : S.δ ≫ₘ (f.mat ≫ₘ r) ≫ₘ i.mat = (f.mat ≫ₘ r) ≫ₘ E.δ ≫ₘ i.mat := by
    rw [e,i.closed₀, after e, f.closed₀]
  have c := congrArg (fun x => x ≫ₘ r) b
  simpa [ir] using c

end

variable {R : Type} [CommRing R] [Nontrivial R] {r : ℕ} {T : Dia (SingleObj (VI.GL R r))}
  {D : Dia (VI R)}

lemma VI.peak (f : T.map (VI.gl R r) ⟶ᵈ D) (rank : ∀ i, (D.X i).rank ≤ r)
    (slope : ∀ i, 2 * (r:ℤ) ≤ D.deg i + 2 * (D.X i).rank) :
    ∃ (U : Dia _) (g : T ⟶ᵈ U) (i : U.map (VI.gl R r) ⟶ᵈ D) (J : Dia _) (p : D ⟶ᵈ J),
      SES i p ∧ Hom.map g (VI.gl R r) ≫ᵈ i = f ∧ ∀ j, 2 ≤ J.deg j := by
  have h := stable_of_arrows (D := D) (p := fun i => (D.X i).rank = r) fun i j e a =>
    le_antisymm (rank _) (e ▸ VI.Hom.rank_le a)
  have small (j : h.high.I) : (h.high.X j).rank < r :=
    lt_of_le_of_ne (rank j.1) j.2
  obtain ⟨U,u⟩ := dia_lift (VI.gl R r) h.low (fun j => ⟨SingleObj.star _,VI.ext j.2.symm⟩)
  obtain ⟨i,s⟩ : ∃ i : U.map (VI.gl R r) ⟶ᵈ D, SES i h.π := by rw [u]; exact ⟨_, h.ses⟩
  have z : f.mat ≫ₘ h.π.mat = 0 := by
    funext j
    refine ((f.deg.seq h.π.deg) j).eq_zero fun a _ => (small a.1).not_ge (VI.Hom.rank_le a.2)
  obtain ⟨g',e⟩ := dia_factor s f z
  obtain ⟨g,rfl⟩ := dia_full (VI.gl R r) g'
  refine ⟨_,g,_,_,_,s,e,fun j => ?_⟩
  have : (D.X j.1).rank < r := small j
  change 2 ≤ D.deg j.1
  have := slope j.1
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
