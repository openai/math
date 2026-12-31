module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AFExact

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace AF.Resolves
variable {C D E : Ac} [Abel D] [Abel E]
variable {i : AF C D} (hi : i.Resolves) {F : AF C E} (hF : i.RelRightExact F)

section construction

omit [Abel D] [Abel E] in
/-- Compatible arrows for descending out of the Kan extension at Y. -/
def Compat (i : AF C D) (F : AF C E) {Y : D} {T : E}
    (c : ∀ A, Mor (i A) Y → Mor (F A) T) : Prop :=
  ∀ ⦃A B⦄ (a : Mor A B) (p : Mor (i B) Y), F.map a ≫ₐ c B p = c A (i.map a ≫ₐ p)

variable {Y : D} {T : E} {c : ∀ A, Mor (i A) Y → Mor (F A) T}

omit [Abel D] [Abel E] in
lemma kills (hc : Compat i F c) {A B} (a : Mor A B) {p : Mor (i B) Y}
    (ha : i.map a ≫ₐ p = 0) : F.map a ≫ₐ c B p = 0 := by
  rw [hc, ha]
  simpa using (hc (0 : Mor A B) p).symm

omit [Abel D] [Abel E] in
lemma Compat.add (hc : Compat i F c) {A} (p q : Mor (i A) Y) :
    c A (p + q) = c A p + c A q := by
  let z : Mor (i (bip A A)) Y := i.map bip.fst ≫ₐ p + i.map bip.snd ≫ₐ q
  have hp : i.map bip.inl ≫ₐ z = p := by
    simp [z, Mor.seq_add, ← Mor.seq_assoc, ← AF.map_seq]
  have hq : i.map bip.inr ≫ₐ z = q := by
    simp [z, Mor.seq_add, ← Mor.seq_assoc, ← AF.map_seq]
  rw [← hp, ← hq, ← hc, ← hc, ← Mor.add_seq, ← Mor.add_seq, ← map_add, ← map_add, hc]

include hi hF

lemma compat_ext (hc : Compat i F c) {d : ∀ A, Mor (i A) Y → Mor (F A) T}
    (hd : Compat i F d) {B} {p : Mor (i B) Y} (hp : p.Epic) (h : c B p = d B p)
    {A} (q : Mor (i A) Y) : c A q = d A q := by
  obtain ⟨_, e, g, he, hg⟩ := hi.refine hp q
  apply (hi.map_epic hF he).cancel.mp
  rw [hc, hd, ← hg, ← hc, ← hd, h]

lemma exists_compat {A B} {k : Mor A B} {p : Mor (i B) Y}
    (hp : ShortExactA (i.map k) p)
    {f : Mor (F B) T} (hf : F.map k ≫ₐ f = 0) :
    ∃ c, Compat i F c ∧ c B p = f := by
  have hzero {Z} (a : Mor Z B) (ha : i.map a ≫ₐ p = 0) : F.map a ≫ₐ f = 0 := by
    obtain ⟨z, rfl⟩ := hi.through hp a ha
    rw [F.map_seq, Mor.seq_assoc, hf, Mor.seq_zero]
  have hcomp {Z} (a b : Mor Z B) (ha : i.map a ≫ₐ p = i.map b ≫ₐ p) :
      F.map a ≫ₐ f = F.map b ≫ₐ f := by
    apply sub_eq_zero.mp
    rw [← Mor.sub_seq, ← map_sub]
    exact hzero _ (by simp [Mor.sub_seq, ha])
  have hex (Z) (q : Mor (i Z) Y) :
      ∃ t : Mor (F Z) T, ∀ {W} (e : Mor W Z) (a : Mor W B),
        i.map a ≫ₐ p = i.map e ≫ₐ q → F.map e ≫ₐ t = F.map a ≫ₐ f := by
    obtain ⟨R, d, b, hd, hb⟩ := hi.refine hp.epic q
    obtain ⟨_, l, hl⟩ := hi.present hd
    obtain ⟨he, he'⟩ := hF hl
    have ht : F.map l ≫ₐ F.map b ≫ₐ f = 0 := by
      rw [← Mor.seq_assoc, ← map_seq]
      exact hzero _ (by
        rw [map_seq, Mor.seq_assoc, hb, ← Mor.seq_assoc, hl.exact.seq_eq_zero, Mor.zero_seq])
    refine ⟨he.desc he' _ ht, ?_⟩
    intro W e a ha
    obtain ⟨_, u, v, hu, hv⟩ := hi.refine hd (i.map e)
    have eq : v ≫ₐ d = u ≫ₐ e := hi.faithful (by simpa using hv)
    apply (hi.map_epic hF hu).cancel.mp
    rw [← Mor.seq_assoc, ← map_seq, ← eq, map_seq, Mor.seq_assoc, ExactA.seq_desc,
      ← Mor.seq_assoc, ← map_seq]
    conv_rhs => rw [← Mor.seq_assoc, ← map_seq]
    exact hcomp _ _ (by
      rw [map_seq, map_seq, Mor.seq_assoc, Mor.seq_assoc, hb, ha,
        ← Mor.seq_assoc, hv, Mor.seq_assoc])
  choose c hc using hex
  refine ⟨c, ?_, ?_⟩
  · intro W Z a q
    obtain ⟨_, e, b, he, hb⟩ := hi.refine hp.epic (i.map a ≫ₐ q)
    apply (hi.map_epic hF he).cancel.mp
    rw [hc _ _ e b hb, ← Mor.seq_assoc, ← map_seq]
    exact hc _ _ _ _ (by rw [map_seq, Mor.seq_assoc, hb])
  · simpa using hc _ p (aid B) (aid B) rfl

omit hi hF

/-- Universal cocone. -/
structure Kan (i : AF C D) (F : AF C E) (Y : D) where
  obj : E
  leg : ∀ A, Mor (i A) Y → Mor (F A) obj
  compat : Compat i F leg
  cancel : ∀ {T} (f g : Mor obj T), (∀ A q, leg A q ≫ₐ f = leg A q ≫ₐ g) → f = g
  fold : ∀ {T} (c : ∀ A, Mor (i A) Y → Mor (F A) T), Compat i F c →
    ∃ f : Mor obj T, ∀ A q, leg A q ≫ₐ f = c A q

omit [Abel D] [Abel E] in
lemma Compat.seq (hc : Compat i F c) {T'} (f : Mor T T') :
    Compat i F fun A q => c A q ≫ₐ f := by
  intro _ _ a p
  rw [← Mor.seq_assoc, hc]

include hi hF
lemma exists_kan (Y : D) : Nonempty (Kan i F Y) := by
  obtain ⟨B, p, hp⟩ := hi.cover Y
  obtain ⟨A, k, hk⟩ := hi.present hp
  obtain ⟨leg, hc, hl⟩ := hi.exists_compat hF hk (F.map k).exact_range.seq_eq_zero
  refine ⟨⟨_, leg, hc, ?_, ?_⟩⟩
  · intro _ f g h
    apply (F.map k).range.short.epic.cancel.mp
    rw [← hl, h]
  · intro T d hd
    refine ⟨(F.map k).exact_range.desc (F.map k).range.short.epic
      (d _ p) (kills hd _ hk.exact.seq_eq_zero), ?_⟩
    intro _ q
    exact hi.compat_ext hF (hc.seq _) hd hp (by rw [hl, ExactA.seq_desc]) q

lemma kan_epic (K : Kan i F Y) {A} {p : Mor (i A) Y} (hp : p.Epic) : (K.leg A p).Epic := by
  apply Mor.epic_of_cancel
  intro _ a b h
  exact K.cancel a b fun _ q =>
    hi.compat_ext hF (K.compat.seq _) (K.compat.seq _) hp h q

lemma kan_exact (K : Kan i F Y) {A B} {k : Mor A B} {p : Mor (i B) Y}
    (hp : ShortExactA (i.map k) p) : ExactA (F.map k) (K.leg B p) := by
  obtain ⟨leg, hc, hl⟩ := hi.exists_compat hF hp (F.map k).exact_range.seq_eq_zero
  obtain ⟨f, hf⟩ := K.fold leg hc
  have h := kills K.compat _ hp.exact.seq_eq_zero
  intro y
  constructor
  · intro hy
    apply (F.map k).exact_range.exists_of_eq_zero
    rw [← hl, ← hf, Mor.seq_apply, hy]; simp
  · rintro ⟨x, rfl⟩
    rw [← Mor.seq_apply, h, Mor.zero_apply]

lemma kan_id {A} (K : Kan i F (i A)) : (K.leg A (aid _)).IsIso := by
  have h : (aid (i A)).Epic := (IsoA.refl _).hom_epic
  obtain ⟨_, k, hk⟩ := hi.present h
  apply Mor.isIso_iff.mpr
  exact ⟨(hi.kan_exact hF K hk).monic_iff.mpr (by
    have hk0 : k = 0 := hi.faithful (by simpa using hk.exact.seq_eq_zero)
    rw [hk0, map_zero]), hi.kan_epic hF K h⟩

end construction

include hi

public theorem lift_right (hF : i.RelRightExact F) :
    ∃ G : AF D E, G.RightExact ∧ Nonempty (AI (i.seq G) F) := by
  let K := fun Y => (hi.exists_kan hF Y).some
  have hm {Y Z} (f : Mor Y Z) :
      ∃ g, ∀ A q, (K Y).leg A q ≫ₐ g = (K Z).leg A (q ≫ₐ f) :=
    (K Y).fold _ (fun _ _ a p => by rw [(K Z).compat, Mor.seq_assoc])
  choose m hm using @hm
  let G : AF D E :=
    { obj := fun Y => (K Y).obj
      map := m
      map_aid := fun _ => (K _).cancel _ _ fun A q => by rw [hm]; simp
      map_seq := fun _ _ => (K _).cancel _ _ fun A q => by
        rw [← Mor.seq_assoc, hm, hm, hm, Mor.seq_assoc]
      map_add := fun _ _ => (K _).cancel _ _ fun A q => by
        rw [hm, Mor.seq_add, Mor.seq_add, hm, hm, Compat.add (K _).compat] }
  have hm : ∀ {Y Z} (f : Mor Y Z) A q, (K Y).leg A q ≫ₐ G.map f = (K Z).leg A (q ≫ₐ f) := hm
  let e : AI F (i.seq G) :=
    { app := fun _ => (hi.kan_id hF (K _)).iso
      natural := fun f => by
        change F.map f ≫ₐ (K _).leg _ (aid _) = (K _).leg _ (aid _) ≫ₐ G.map (i.map f)
        rw [(K _).compat, hm]; simp }
  refine ⟨G, rightExact_iff.mpr ?_, ⟨e.symm⟩⟩
  intro X Y Z f g h
  obtain ⟨B, p, hp⟩ := hi.cover Y
  obtain ⟨A, k, hk⟩ := hi.present hp
  obtain ⟨L, l, s, q, hl, _, _, he⟩ := hi.adjacent h hk
  have ep := hi.kan_epic hF (K Y) hp
  have ep' := hi.kan_epic hF (K Z) hl.epic
  rw [← hm] at ep'
  refine ⟨?_, ep'.of_seq⟩
  intro y
  constructor
  · intro hy
    obtain ⟨b, rfl⟩ := ep y
    obtain ⟨a, rfl⟩ := (hi.kan_exact hF (K Z) hl).exists_of_eq_zero (y := b)
      (by rw [← hm, Mor.seq_apply]; exact hy)
    exact ⟨(K X).leg L q a, by
      rw [← Mor.seq_apply, hm, ← he, ← (K Y).compat, Mor.seq_apply]⟩
  · rintro ⟨x, rfl⟩
    rw [← Mor.seq_apply, ← G.map_seq, h.exact.seq_eq_zero, map_zero, Mor.zero_apply]

public theorem exact_of_mono {G : AF D E} (hG : G.RightExact)
    (hm : ∀ ⦃A B⦄ ⦃l : Mor A B⦄, (i.map l).Monic → (G.map (i.map l)).Monic) :
    G.Exact := by
  intro X Y Z f g h
  obtain ⟨e, eg⟩ := hG h.exact h.epic
  refine ⟨?_, e, eg⟩
  obtain ⟨B, p, hp⟩ := hi.cover Y
  obtain ⟨A, k, hk⟩ := hi.present hp
  obtain ⟨L, l, s, q, hl, rfl, hq, he⟩ := hi.adjacent h hk
  apply Mor.monic_iff.mpr
  intro x hx
  obtain ⟨a, rfl⟩ := hG.map_epic hq.epic x
  rw [← Mor.seq_apply, ← map_seq, ← he, map_seq, Mor.seq_apply] at hx
  obtain ⟨b, hb⟩ := (hG hk.exact hp).1.exists_of_eq_zero hx
  rw [map_seq, map_seq, Mor.seq_apply] at hb
  rw [← hm hl.monic hb]
  exact (hG hq.exact hq.epic).1.apply_eq_zero _

public theorem lift_exact (hF : i.RelExact F) :
    ∃ G : AF D E, G.Exact ∧ Nonempty (AI (i.seq G) F) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := hi.lift_right hF.rightExact
  refine ⟨G, hi.exact_of_mono hG ?_, ⟨e⟩⟩
  intro A B l hl
  exact (hF.mono hl).of_iso _ _ (e.symm.natural l)

end AF.Resolves
end OAI.NumberTheory.Langlands
