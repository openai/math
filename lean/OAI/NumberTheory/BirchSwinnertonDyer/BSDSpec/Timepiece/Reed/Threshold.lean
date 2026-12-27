module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Record


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {L : Levels} {W : Windows p (len : C → ℝ) L}
  {M : Type} {k : Keys (Cp p) M W} {i : L.Index} {μ : M} {rev : Bool}
  {u : Pitch} {c : Console (Cp p) (End (W.V i)) u}

omit [Length C] in
/-- Factor the word so that already at one step, all the selected
markers have passed their tightest threshold. -/
private lemma bottleneck {I : Type*} {tag : I → M}
    (f : I → End X) (A : I → Subobject X) (hit : ∀ i x, f i ❯ x ∈ A i)
    (chain : ∀ i j, tag i = tag j → A i ≤ A j ∨ A j ≤ A i)
    (comm : ∀ i j, tag i ≠ tag j → Commute (f i) (f j))
    (pres : ∀ i j, tag i ≠ tag j → Pres (f i) (A j)) (E : Set M) (l : List I) :
    ∃ g h, (l.map f).prod = g * h ∧
      (∀ i, tag i ∉ E → Commute (f i) g) ∧
      (∀ i ∈ l, tag i ∈ E → ∀ x, h ❯ x ∈ A i) := by
  induction l generalizing E with
  | nil => exact ⟨1,1,by simp,fun _ _ => Commute.one_right _,by simp⟩
  | cons i l ih =>
    by_cases late : tag i ∈ E ∧ ∃ j ∈ l, tag i = tag j ∧ A j ≤ A i
    · obtain ⟨hi,j,hj,hij,le⟩ := late
      obtain ⟨g,h,e,c,b⟩ := ih E
      refine ⟨f i * g,h,by simp [e,mul_assoc],fun k hk =>
        (comm k i (fun t => hk (t.symm ▸ hi))).mul_right (c k hk),?_⟩
      intro k hk hm x
      rcases List.mem_cons.mp hk with rfl | hk
      · exact mem_of_le le (b j hj (hij ▸ hm) x)
      · exact b k hk hm x
    obtain ⟨g,h,e,c,b⟩ := ih (E \ {tag i})
    refine ⟨g,f i * h,?_,fun k hk => c k (fun t => hk t.1),?_⟩
    · rw [List.map_cons,List.prod_cons,e,← mul_assoc,(c i (by simp)).eq,mul_assoc]
    intro k hk hm x
    rw [mul_act]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hit _ _
    by_cases eq : tag i = tag k
    · rcases chain i k eq with le | le
      · exact mem_of_le le (hit i _)
      · exact (late ⟨eq.symm ▸ hm,k,hk,eq,le⟩).elim
    exact pres _ _ eq (b k hk ⟨hm,Ne.symm eq⟩ x)

private lemma half (P U : End X) (hu : IsUnit U) (comm : Commute U P)
    (c : ℤ) (hc : IsUnit (U - c))
    (S : Bool → Subobject X) (large : ∀ b, size (reach P) ≤ size (S b))
    (fix : ∀ x ∈ S false ⊓ S true, P ❯ x = x) :
    len X / 2 ≤ rk (End.coeHom (U - c • P)) := by
  let D := dead (U - c • P)
  let T := S false ⊓ S true
  have eq x (hx : x ∈ D) : U ❯ x = (c : End X) ❯ P ❯ x := by
    rwa [mem_dead,zsmul_eq_mul,sub_act,mul_act,sub_eq_zero] at hx
  have le : D ⊔ T ≤ reach P := by
    refine sup_le (FM.le_iff.mpr fun {x} hx => ?_)
      (FM.le_iff.mpr fun {x} hx => mem_reach.mpr ⟨x,fix x hx⟩)
    let u := hu.unit
    have h : Commute (u : End X) P := comm
    have z : (↑u⁻¹ : End X) * U = 1 := u.inv_mul
    rw [← one_act x, ← z, mul_act, eq x hx]
    exact Sends.reach_of_comm h.units_inv_left (Sends.reach_of_comm .intCast_left
      (act_mem_reach ..))
  have disj : D ⊓ T = ⊥ := by
    refine bot_unique (FM.le_iff.mpr fun {x} hx => (FM.mem_bot _).mpr ?_)
    obtain ⟨h,k⟩ := FM.mem_inf.mp hx
    have e : (↑hc.unit⁻¹ : End X) * (U - c) = 1 := hc.unit.inv_mul
    rw [← one_act x, ← e, mul_act, sub_act, eq x h, fix x k, sub_self, map_zero]
  have d := size_inf_add_size_sup D T
  rw [disj,size_bot] at d
  have k : size D + rk (End.coeHom (U - c • P)) = len X := size_kernel_add_rk _
  linarith [size_nonneg T, size_mono le, size_inf_add_size_sup (S false) (S true),
    large true, large false, size_le_len (S false ⊔ S true)]

variable {S : Stack (Cp p) M W}

private lemma tests (e : Elementary S k) (μ b t) :
    IsIdempotentElem (k.op i μ b t) ∧
      ∃ d : Bool → ℝ, reach (k.op i μ b t) =
        k.jet i μ false 0 (d false) ⊓ k.jet i μ true 0 (d true) := by
  obtain ⟨J,N,h⟩ : ∃ J N, Projects (k.op i μ b t) (k.H i μ b J) N := by
    have pos := (e.proper.pos μ).le
    rw [e.normalize]
    cases t with
    | freq J => exact ⟨_,_,e.frequency _ _ _ _ (clipBand_in pos J)⟩
    | taylor J a => exact ⟨_,_,e.taylor _ _ _ _ _ ((clipBand_in pos J).taylor a)⟩
  have eq : reach _ = _ := h.2.1
  refine ⟨h.1, fun d => if d = b then J.fst else k.width μ - J.snd,?_⟩
  rw [eq]
  cases b
  · rfl
  · exact inf_comm ..

omit [Length C] in
private lemma fix_list (l : List (End X)) (x : El X) (h : ∀ f ∈ l, f ❯ x = x) :
    l.prod ❯ x = x := by
  induction l with
  | nil => exact one_act _
  | cons f l ih =>
    rw [List.prod_cons,mul_act,ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))]
    exact h f List.mem_cons_self

theorem Reads.half_bound {a : Action (timbre p) len (W.V i)}
    (e : Elementary S k) (s : SoundsAll k i) (ha : Reads k i a)
    (x : (timbre p).A) (hx : ∀ c : ℤ, IsUnit (x - c))
    (c : ℤ) (l : List (End (W.V i))) (hl : ∀ f ∈ l, ∃ μ rev t, f = k.op i μ rev t) :
    len (W.V i) / 2 ≤ rank len (a.scalar x - c • l.prod) := by
  let I := {f // f ∈ l}
  let f : I → End _ := Subtype.val
  choose μ b t op using show ∀ j, ∃ μ b t, f j = k.op i μ b t from
    fun j => hl _ j.property
  have data j : IsIdempotentElem (f j) ∧
      ∃ d : Bool → ℝ, reach (f j) =
        k.jet i (μ j) false 0 (d false) ⊓ k.jet i (μ j) true 0 (d true) := by
    rw [op]; exact tests e ..
  choose d eq using fun j => (data j).2
  let A r j := k.jet i (μ j) r 0 (d j r)
  have bar r : ∃ S : Subobject (W.V i), size (reach l.prod) ≤ size S ∧
      ∀ j, S ≤ A r j := by
    refine (show _ → _ from ?_) (bottleneck (tag := μ) f (A r) ?_ ?_ ?_ ?_ Set.univ l.attach)
    · rintro ⟨g,h,fac,-,ok⟩
      refine ⟨reach h,?_,fun j => FM.le_iff.mpr fun {x} hx => ?_⟩
      · have e : l.attach.map f = l := (List.attach_map_val (f := id)).trans (List.map_id ..)
        rw [e] at fac
        rw [fac]
        exact rk_comp_le_left (End.coeHom h) (End.coeHom g)
      · obtain ⟨y,rfl⟩ := mem_reach.mp hx
        exact ok j (List.mem_attach ..) trivial y
    · intro j y
      have h := act_mem_reach (f j) y
      rw [eq,FM.mem_inf] at h
      cases r; exact h.1; exact h.2
    · intro j k' same
      obtain ⟨u,p,s⟩ := s (μ k') r
      unfold A
      rw [same,s.jet,s.jet]
      rcases le_total (d j r) (d k' r) with h | h
      · exact Or.inr (p.van_anti _ h)
      · exact Or.inl (p.van_anti _ h)
    · intro j k' ne
      rw [op,op]
      exact e.commute _ _ _ _ _ _ _ ne
    · intro j k' ne
      rw [op]
      exact Sends.dead_of_comm (e.commute _ _ _ _ _ _ _ ne)
  choose B large sub using bar
  have un c := (hx c).map a.scalar
  simp only [map_sub,map_intCast] at un
  refine half l.prod (a.scalar x) (by simpa using un 0) (.list_prod_right _ _ ?_)
    c (un c) B large ?_
  · intro g hg
    obtain ⟨μ,b,t,rfl⟩ := hl g hg
    exact ha.commute (.inr x) ..
  · intro y hy
    refine fix_list _ _ (fun g hg => ?_)
    let j : I := ⟨g,hg⟩
    refine (mem_reach_idem (data j).1).mp ?_
    rw [eq]
    exact mem_of_le (inf_le_inf (sub false j) (sub true j)) hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
