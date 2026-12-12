module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.TorusPowers

/-!
# Common kernel of rational characters
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp} {S : G.QSub}

def charterAll (G : QGrp) : G.QSub := QSub.cap (fun χ : G.Char => χ.kernel)

/-- Identity component of intersection of kernels of all
rational characters. -/
def charter (G : QGrp) : G.QSub := G.charterAll.component

lemma conn_charter (G : QGrp) : G.charter.Conn := G.charterAll.conn_component

lemma normal_charter (G : QGrp) : G.charter.Normal :=
  (QSub.normal_cap _ (fun χ : G.Char => χ.normal_kernel)).component

lemma mem_charterAll (x : G) :
    x ∈ G.charterAll.inside ↔ ∀ χ : G.Char, χ x = 1 := by
  rw [charterAll,QSub.mem_cap]
  exact forall_congr' fun χ => χ.mem_kernel x

lemma charter_eq (χ : G.Char) {x} (hx : x ∈ G.charter.inside) : χ x = 1 :=
  (mem_charterAll _).mp (G.charterAll.component_le hx) χ

lemma le_charter (hs : S.Conn)
    (h : ∀ χ : G.Char, ∀ x ∈ S.inside, χ x = 1) :
    S ≤ G.charter :=
  (QSub.le_component hs).mpr fun x hx => (mem_charterAll _).mpr fun χ => h χ x hx

lemma Hom.push_bot_iff (f : G.Hom H) (S : G.QSub) :
    f.push S = ⊥ ↔ ∀ x ∈ S.inside, f x = 1 := by
  rw [← le_bot_iff,f.push_le,f.pull_push_iff]
  simp only [QSub.mem_bot]

lemma le_charter_of_finite (hs : S.Conn)
    (h : ∀ χ : G.Char, (χ '' (S.inside : Set G)).Finite) :
    S ≤ G.charter := by
  refine le_charter hs fun χ => (χ.push_bot_iff S).mp (QSub.eq_bot (χ.conn_push hs) ?_)
  rw [χ.inside_push]
  exact h χ

lemma Hom.push_charter_le (f : G.Hom H) : f.push G.charter ≤ H.charter := by
  refine le_charter (f.conn_push G.conn_charter) fun χ y hy => ?_
  obtain ⟨x,hx,rfl⟩ := (f.mem_push ..).mp hy
  exact charter_eq (χ.comp f) hx

lemma Hom.charter_mem (f : G.Hom H) {x} (hx : x ∈ G.charter.inside) :
    f x ∈ H.charter.inside :=
  f.push_charter_le ((f.mem_push ..).mpr ⟨x,hx,rfl⟩)

lemma Hom.push_charter (f : G.Hom H) (hf : Function.Surjective f)
    (hfin : Finite f.hom.ker) : f.push G.charter = H.charter := by
  refine le_antisymm f.push_charter_le ?_
  rw [← f.push_pull_component hf H.conn_charter]
  let T := f.pull H.charter
  refine f.push_mono (le_charter_of_finite T.conn_component (fun χ => ?_))
  obtain ⟨n,ψ,hn,hψ⟩ := f.char_factor hf hfin χ
  refine (finite_gm_root hn).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (hψ x).trans (charter_eq ψ ((f.mem_pull ..).mp (T.component_le hx)))

lemma charter_pair :
    (G.pair H).charter = G.charter.cross H.charter := by
  apply QSub.ext_mem
  intro x; rw [QSub.mem_cross]
  refine ⟨fun h => ⟨fst.charter_mem h,snd.charter_mem h⟩,fun h => ?_⟩
  rw [← both_unpair x,both_split]
  exact mul_mem ((inl H).charter_mem h.1) ((inr G).charter_mem h.2)

lemma SplitTorus.charter_bot (hg : G.SplitTorus) : G.charter = ⊥ :=
  bot_unique fun x hx => (QSub.mem_bot x).mpr
    (hg.ext fun χ => by rw [map_one,charter_eq χ hx])

namespace Hom
variable {L : QGrp}

lemma surj_merge (a : G.Hom L) (b : H.Hom L) (h)
    (hs : ∀ z, ∃ x y, a x * b y = z) : Function.Surjective (a.merge b h) := by
  intro z
  obtain ⟨x,y,rfl⟩ := hs z
  exact ⟨both x y, by rw [merge_apply,fst_both,snd_both]⟩

lemma finite_merge (a : G.Hom L) (b : H.Hom L) (h)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (hf : (range a ∩ range b).Finite) :
    Finite (a.merge b h).hom.ker := by
  let N := (a.merge b h).hom.ker
  have e (x : N) : b (snd x.val) = (a (fst x.val))⁻¹ :=
    eq_inv_of_mul_eq_one_right x.property
  let f (x : N) : ↥(range a ∩ range b) :=
    ⟨a (fst x.val),⟨_,rfl⟩,⟨(snd x.val)⁻¹, by rw [map_inv,e,inv_inv]⟩⟩
  have := hf.to_subtype
  refine Finite.of_injective f (fun x y hxy => Subtype.ext ?_)
  have he : a (fst x.val) = a (fst y.val) := congrArg Subtype.val hxy
  exact pair_ext (ia he) (ib (by rw [e,e,he]))

end Hom

lemma MixedTorus.compact_charter (hg : G.MixedTorus) : G.charter.group.CompactType := by
  obtain ⟨tg,S,C,a,b,hs,-,kc,ia,ib,u,v⟩ := hg
  have e := (a.merge b (fun x y => Torus.comm tg _ _)).push_charter
    (a.surj_merge b _ u) (a.finite_merge b _ ia ib v)
  rw [charter_pair, hs.charter_bot] at e
  have r (x : G.charter.group) : G.charter.inc x ∈ range b := by
    obtain ⟨y,hy,he⟩ := (Hom.mem_push ..).mp (e.ge (G.charter.inc_mem x))
    rw [QSub.mem_cross,QSub.mem_bot] at hy
    rw [← he,Hom.merge_apply,hy.1,map_one,one_mul]
    exact ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := b.lift ib _ r
  exact kc.of_inj i (fun x y h => G.charter.injective (by rw [← hi,← hi,h]))
