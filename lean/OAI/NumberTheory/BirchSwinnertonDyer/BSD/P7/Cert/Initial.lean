module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert.Frame

/-!
# Initial frame

Front: interleaved digits of v. Auxiliary observation: high response
words and spares. Sink row observation: high digits of the corresponding
word, after changing that coordinate to the row linear form.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert
open Plan Arch

variable {p : Plan} {n : ℕ}
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Source p n Y} {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
variable (G : Near S g)

namespace Initial

abbrev Tail (p : Plan) (n : ℕ) :=
  (Σ i : Fin p.u, Fin (p.tail n i)) ⊕
    (Σ i : Fin p.u, Fin (p.e n i)) ⊕ (Fin p.u × Fin (p.b n))

abbrev Index (p : Plan) (n : ℕ) := Slot p.r (p.M n) (Tail p n)

lemma cardTail : Fintype.card (Tail p n) = 2 * p.u * p.b n := by
  simp only [Tail, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
  rw [← hiSum, ← add_assoc, add_comm _ (p.hiSum n), p.hi_tail, mul_assoc, two_mul]

def base (p : Plan) (n : ℕ) : Frame p.toRadix (p.Active n) p.r (p.M n) (Tail p n) where
  front a := a.1
  tail a := Sum.elim (fun ij => p.digit (a.2.1.1 ij.1) ij.2.val)
    (Sum.elim (fun ij => p.digit (a.2.1.2 ij.1) ij.2.val) (fun ij => p.digit (a.2.2 ij.1) ij.2.val))
  inj _ _ hf ht := by
    refine Prod.ext hf (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      refine funext fun i => p.eq_of_digit (fun j hj => ?_)
    · exact congrFun ht (.inl ⟨i,⟨j,hj⟩⟩)
    · exact congrFun ht (.inr (.inl ⟨i,⟨j,hj⟩⟩))
    · exact congrFun ht (.inr (.inr (i,⟨j,hj⟩)))
  card := by rw [card_active, T, Nat.card_eq_fintype_card, cardTail]

def auxTail (p : Plan) (n : ℕ) : Finset (Tail p n) :=
  Finset.univ.map Function.Embedding.inr

/-- First `auxTail`, then remaining tail digits. -/
def stamp (k : Tail p n) := if k ∈ auxTail p n then 0 else 1

/-- The digit masks for auxiliary (`none`) and sink (`some` side) tests. -/
def sels (p : Plan) (n : ℕ) : Option (Fin p.r) → Finset (Index p n)
  | none => (auxTail p n).map Function.Embedding.inr
  | some i => slots (p.low n) i

lemma aux_time (k : Index p n) :
    k ∈ sels p n none ↔ time stamp k = p.M n * p.r := by
  rcases k with ⟨⟨i,j⟩⟩|⟨k⟩
  · simp [sels, time, (tick_lt i j.isLt).ne]
  · simp [sels, time, stamp]

lemma disjoint : Pairwise (fun i j => Disjoint (sels p n i) (sels p n j)) := by
  have h (i : Fin p.r) : Disjoint (sels p n none) (sels p n (some i)) := by
    rw [Finset.disjoint_left]
    intro k hk hi
    obtain ⟨j,_,rfl⟩ := mem_slots.mp hi
    simp [sels] at hk
  rintro (_|i) (_|j) hij
  · contradiction
  · exact h _
  · exact (h _).symm
  · exact disjoint_slots _ (fun he => hij (congrArg some he))

/-- Row linear form substitution for sink z. -/
def changeFront (z : Fin p.r × Z) (v : Front p.toRadix p.r (p.M n)) (i : Fin p.r) : p.W (p.M n) :=
  if i = z.1 then G.row z ⬝ᵥ v else v i

lemma tri (z : Fin p.r × Z) : Tri (changeFront G z) := by
  intro v w m h i
  unfold changeFront
  split
  · next he =>
      subst i
      rw [← dotProduct_sub]
      rw [show v z.1 - w z.1 = Pi.single z.1 1 ⬝ᵥ (v-w) by simp, ← sub_dotProduct, pow_succ']
      refine Finset.dvd_sum (fun j _ => mul_dvd_mul ?_ (h j))
      simpa [Pi.single_apply] using G.parity z j
  · simp

/-- Frame for sink z. -/
def row (z : Fin p.r × Z) : Frame p.toRadix (p.Active n) p.r (p.M n) (Tail p n) :=
  { base p n with
    front a := changeFront G z a.1
    inj a b hf ht := (base p n).inj a b ((tri G z).injective hf) ht }

local notation "H" => p.M n - p.low n
local notation "P" => p.main n
local notation "L" => p.lowGen n

/-- On an edge the initial reading determines the corresponding sink's
high digits up to an absolute carry. -/
theorem high_list (good : p.Good n) (y : Fin p.N × Y) (z : Fin p.r × Z)
    (hyz : 0 < g.f y z) (d : p.Active n) :
    ∃ l : Finset (p.W (H)), l.card ≤ p.cap n ∧
      ∀ d' : p.Active n, S.initial y d d' → (L).high (H) (G.row z ⬝ᵥ d'.1) ∈ l := by
  classical
  obtain ⟨c,hc,hrow⟩ := G.near y z hyz
  let x := G.row z ⬝ᵥ S.o y d.1
  refine ⟨(box p.E (p.radius n)).image (fun i => (L).high (H) x + p.wd _ i),
    Finset.card_image_le.trans (p.box_le_cap n), fun d' hd => Finset.mem_image.mpr ?_⟩
  let m := S.m y d'.1
  let a := (P).rep m * c
  have hx : G.row z ⬝ᵥ d'.1 = x + p.wd _ a := by
    unfold x a m
    rw [((S.stage_rel ..).mp hd).1, Source.o, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hrow, map_mul, sub_add_cancel]
  obtain ⟨i,hhigh,hi⟩ := (L).high_add_small
    (show p.low n + (H) ≤ p.M n by have := p.low_le_M n; omega) x a
  refine ⟨i, mem_box.mpr ?_, by rw [hx, hhigh]⟩
  have ha : ‖embed a / (L).arch‖ ≤ apron p.E := by
    have eq : embed a / (L).arch =
        embed ((P).rep m) / (P).arch * (embed c * (P).arch / (L).arch) := by
      unfold a; rw [map_mul]
      funext j
      simp only [Pi.mul_apply, Pi.div_apply]
      field_simp [(P).arch_ne j]
    rw [eq]
    refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans ?_)
    exact (P).norm_rep m
  apply (norm_le_norm_sub_add ..).trans ((add_le_add hi ha).trans ?_)
  apply le_trans _ (pow_le_pow_right₀ (p.one_le_B n)
    (show 2 ≤ 1000*p.u by have := p.u_pos; omega))
  nlinarith only [good.apron, good.B]

-- Local abbreviation for observation on a slot set.
def read {α ι : Type} {q : ℕ} [DecidableEq ι] (e : Obs.DigitCode α ι q) (s : Finset ι) :=
  Obs.full.fst.comap (e.trans (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Fin q)))

lemma read_rel {α ι : Type} {q : ℕ} [DecidableEq ι] (e : Obs.DigitCode α ι q)
    (s : Finset ι) (a b : α) : read e s a b ↔ ∀ i ∈ s, e a i = e b i := by
  simp [read, funext_iff]

end Initial
open Initial

theorem initial (good : p.Good n) : G.InitialCert := by
  let l := p.lowGen n
  refine ⟨Index p n, inferInstance, inferInstance, (base p n).code l, time stamp, sels p n,
    read ((base p n).code l) (sels p n none),
    fun z => read ((row G z).code l) (slots (p.low n) z.1),
    ?_, Initial.disjoint, ?_, fun i => card_slots _ i, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, cardTail, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, T]
  · simp [sels, auxTail, hiSum, Fintype.card_sigma]
  · exact ⟨fun i j he hi => (aux_time j).mpr (he ▸ (aux_time i).mp hi), _, read_rel _ _,
      fun _ _ _ => Iff.rfl⟩
  · intro z
    exact ⟨time_slots _, _, read_rel _ _,
      Frame.prefix_tri _ _ _ (tri G z) (fun _ => rfl) _ (.inl rfl)⟩
  · intro y
    refine Obs.listBound_of_forall _ _ fun a b hab => ?_
    obtain ⟨hx,hs⟩ := S.initial_aux y hab
    rw [read_rel]
    intro k hk
    obtain ⟨k,hk',rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨(⟨⟨i,j⟩⟩|⟨⟨i,j⟩⟩),_,rfl⟩ := Finset.mem_map.mp hk'
    · change p.digit (a.2.1.2 i) _ = p.digit (b.2.1.2 i) _
      rw [hx]
    · change p.digit (a.2.2 i) _ = p.digit (b.2.2 i) _
      rw [hs]
  · intro y z hyz
    refine Obs.listBound_of_cover _ _ _ _ ?_ (high_list G good y z hyz)
    intro a b hab
    rw [read_rel, Frame.slots_iff]
    simpa [row, changeFront] using hab

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert
