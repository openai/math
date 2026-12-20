module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Folio

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory Witt OAI.NumberTheory.RankCircuits Spectrum Momentum
open scoped RealInnerProductSpace

variable {S : Scene} (F : Frame S) {p : Nat.Primes} {D : Type} [AddCommGroup D]
  {α : Type} [Finite α] [Nonempty α]

lemma row_neg (r : Row p D) (x : D) :
    (p.val : Ainf p) ^ r.k ∣ r.val (-x) - -r.val x := by
  have a := r.add (-x) x
  have b := r.add 0 0
  rw [neg_add_cancel] at a
  rw [zero_add] at b
  convert dvd_neg.mpr (dvd_add a b) using 1
  ring

variable [DigitAPI] (x : F.M)

lemma ask_add (f g : α → D) {l : Folio p D F.M} (ok : l.OK) :
    ask F x (f+g) l ≤ ask F x f l + ask F x g l := by
  have s : stamp S p (F.site x) (f+g) ≤ ask F x f l + ask F x g l := by
    refine (stamp_le_add _ _ _ ?_).trans
      (add_le_add (stamp_le_ask ..) (stamp_le_ask ..))
    exact fun _ _ h k => congrArg₂ (· + ·) h k
  rw [ask_le_iff]
  refine ⟨s, ?_⟩
  rintro ⟨r,h⟩ hr
  refine ((digitLaw F).congr x ((r.val ∘ f) + (r.val ∘ g)) (r.val ∘ (f+g)) r.k (ok _ hr)
    (fun a => r.add (f a) (g a))).trans ?_
  apply add_le_token
  · exact ((digitLaw F).add x _ _ _ (ok _ hr)).trans (add_le_add
      (digit_le_ask F x f hr) (digit_le_ask F x g hr))
  · exact (stamp_le _ _ _ (fun _ _ => congrArg r.val)).trans s

lemma ask_neg (f : α → D) {l : Folio p D F.M} (ok : l.OK) :
    ask F x (-f) l = ask F x f l := by
  suffices h : ∀ g : α → D, ask F x (-g) l ≤ ask F x g l from
    le_antisymm (h f) (by simpa using h (-f))
  intro g
  have s : stamp S p (F.site x) (-g) ≤ ask F x g l :=
    le_trans (stamp_le _ _ _ (fun _ _ h => congrArg Neg.neg h)) (stamp_le_ask ..)
  rw [ask_le_iff]
  refine ⟨s, ?_⟩
  rintro ⟨r,h⟩ hr
  refine ((digitLaw F).congr x (-(r.val ∘ g)) (r.val ∘ (-g)) r.k (ok _ hr)
    (fun a => row_neg r (g a))).trans ?_
  rw [(digitLaw F).neg x _ _ (ok _ hr)]
  exact add_le_token (digit_le_ask F x g hr)
    ((stamp_le _ _ _ (fun _ _ => congrArg r.val)).trans s)

lemma ask_shear (f g : α → D) {l : Folio p D F.M} (ok : l.OK) :
    ask F x f l + ask F x (g-f) l = ask F x f l + ask F x g l := by
  have a := ask_add F x f (g-f) ok
  rw [add_sub_cancel] at a
  have b := ask_add F x (-f) g ok
  rw [ask_neg F x f ok, neg_add_eq_sub] at b
  exact le_antisymm
    (add_le_token (le_add_of_nonneg_right (token_nn _)) b)
    (add_le_token (le_add_of_nonneg_right (token_nn _)) a)

lemma ask_const (d : D) {l : Folio p D F.M} (ok : l.OK) :
    ask F x (fun _ : α => d) l = 0 := by
  refine le_antisymm ?_ (token_nn _)
  rw [ask_le_iff]
  exact ⟨(stamp_const ..).le, fun r hr => ((digitLaw F).const x _ _ (ok r hr)).le⟩

abbrev roll (f : α → D) (rs : List (Row p D)) (h : F.M → ℝ) :=
  ask F x f (Folio.uniform rs h)

variable (f : α → D) (rs : List (Row p D))

lemma roll_zero : roll F x f rs 0 = stamp S p (F.site x) f := by
  refine le_antisymm ?_ (stamp_le_ask ..)
  rw [roll, ask_le_iff]
  refine ⟨le_rfl, ?_⟩
  intro r hr
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
  dsimp
  rw [(digitLaw F).zero]
  exact stamp_le _ _ _ (fun _ _ => congrArg u.val)

lemma roll_mono {h g} (i : Licit h) (j : Licit g)
    (a : ∀ᵐ q ∂Λ F.M, h q ≤ (g q)⁺) :
    roll F x f rs h ≤ roll F x f rs g := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [roll, Folio.uniform, List.map_cons, ask_cons]
    exact add_le_add ((digitLaw F).mono x _ _ i j a) ih

lemma roll_move (y) {h g} (i : Licit h) (j : Licit g)
    (a : ∀ᵐ q ∂Λ F.M, g q ≤ ((h q)⁺ - ⟪y-x,q⟫)⁺) :
    roll F y f rs g ≤ roll F x f rs h + stamp S p (F.site y) f := by
  rw [roll, ask_le_iff]
  refine ⟨le_add_of_nonneg_left (token_nn _), ?_⟩
  intro r hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  refine ((digitLaw F).move x y _ _ i j a).trans (add_le_add ?_ ?_)
  · exact digit_le_ask F x f (show (u,h) ∈ Folio.uniform rs h from
      List.mem_map.mpr ⟨u,hu,rfl⟩)
  · exact stamp_le _ _ _ (fun _ _ => congrArg u.val)

lemma roll_join {h g} (i : Licit h) (j : Licit g) :
    roll F x f rs h + roll F x f rs g =
      roll F x f rs (fun q => max (h q) (g q)) := by
  induction rs with
  | nil => exact token_sq _
  | cons r rs ih =>
    simp only [roll, Folio.uniform, List.map_cons, ask_cons] at *
    rw [add_add_add_comm, ih, (digitLaw F).join x _ _ i j]

lemma roll_frob {h} (i : Licit h) (j : ℤ) :
    roll F x f (rs.map fun r => r.phi j) (swing p j h) = roll F x f rs h := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [roll, Folio.uniform, List.map_cons, ask_cons]
    exact congrArg₂ (· + ·) ((digitLaw F).frob x _ _ i j) ih

lemma roll_cover {h} (i : Licit h) {K : Type} (s : Finset K)
    (g : K → F.M → ℝ) (j : ∀ k, Licit (g k))
    (b : ∀ k q, g k q ≤ (h q)⁺)
    (a : ∀ q, 0 < h q → ∃ k ∈ s, h q ≤ g k q) :
    stamp S p (F.site x) f + ∑ k ∈ s, roll F x f rs (g k) =
      roll F x f rs h := by
  classical
  have env (t : Finset K) : ∃ u, Licit u ∧ (∀ k ∈ t, g k ≤ u) ∧ (∀ q, u q ≤ (h q)⁺) ∧
      stamp S p (F.site x) f + ∑ k ∈ t, roll F x f rs (g k) =
        roll F x f rs u := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨0,.zero,by simp, fun _ => posPart_nonneg _, by simp [roll_zero]⟩
    | @insert k t hk ih =>
      obtain ⟨u,l,m,r,e⟩ := ih
      refine ⟨_,(j k).max l, ?_, fun q => max_le (b _ _) (r _), ?_⟩
      · intro z hz q
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact le_max_left ..
        · exact (m z hz q).trans (le_max_right ..)
      · rw [Finset.sum_insert hk, add_left_comm, e, roll_join _ _ _ _ (j k) l]
  obtain ⟨u,l,m,r,e⟩ := env s
  rw [e]
  refine le_antisymm (roll_mono F x f rs l i (.of_forall r)) (roll_mono F x f rs i l ?_)
  filter_upwards with q
  rcases le_or_gt (h q) 0 with z|z
  · exact z.trans (posPart_nonneg _)
  obtain ⟨k,hk,w⟩ := a q z
  exact (w.trans (m k hk q)).trans le_sup_left

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
