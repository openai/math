module
public import OAI.NumberTheory.BSD.Cat.Cyl.Corr

/-!
# Direct sum of relations

This operation on relations is useful for reducing operations including
composition and addition to cut operations and arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Corr

variable {C : Stage} {X Y Z U V W : C.Obj}

/-- Direct sum of relations. -/
def prodMap (r : Corr X Y) (s : Corr U V) : Corr (X ×ₒ U) (Y ×ₒ V) :=
  .ofCut (((X.fst U).prodMap (Y.fst V)).comap r.cut ⊓
    ((X.snd U).prodMap (Y.snd V)).comap s.cut)

@[simp] theorem prodMap_apply {r : Corr X Y} {s : Corr U V} {a b} :
    r.prodMap s a b ↔ r a.1 b.1 ∧ s a.2 b.2 := .rfl

theorem prodMap_cut (r : Corr X Y) (s : Corr U V) :
    (r.prodMap s).cut = ((X.fst U).prodMap (Y.fst V)).comap r.cut ⊓
      ((X.snd U).prodMap (Y.snd V)).comap s.cut := rfl

theorem prodMap_cut' (r : Corr X Y) (s : Corr U V) :
    (r.prodMap s).cut = (((X.fst U).prodMap (Y.fst V)).prod
      ((X.snd U).prodMap (Y.snd V))).comap (r.cut.prod s.cut) := rfl

theorem corr_prodMap (f : X ⟶ₒ Y) (g : U ⟶ₒ V) :
    (f.prodMap g).corr = f.corr.prodMap g.corr :=
  Corr.ext fun _ _ => Prod.ext_iff

theorem prodMap_diag (X Y : C.Obj) :
    (diag X).prodMap (diag Y) = diag (X ×ₒ Y) :=
  Corr.ext fun a b => (show a = b ↔ _ from Prod.ext_iff).symm

theorem prodMap_trans (r : Corr X Y) (s : Corr Y Z) (t : Corr U V) (p : Corr V W) :
    (r ;;ₒ s).prodMap (t ;;ₒ p) = r.prodMap t ;;ₒ s.prodMap p := by
  ext
  simp only [trans_apply, prodMap_apply]
  exact ⟨fun ⟨⟨y, hr, hs⟩, v, ht, hp⟩ => ⟨(y, v), ⟨hr, ht⟩, hs, hp⟩,
    fun ⟨_, ⟨hr, ht⟩, hs, hp⟩ => ⟨⟨_, hr, hs⟩, _, ht, hp⟩⟩

theorem rev_prodMap (r : Corr X Y) (s : Corr U V) :
    (r.prodMap s).rev = r.rev.prodMap s.rev := rfl

theorem prodMap_mono {r r' : Corr X Y} {s s' : Corr U V} (hr : r ≤ r') (hs : s ≤ s') :
    r.prodMap s ≤ r'.prodMap s' := by
  rw [le_def] at *
  simp only [prodMap_apply]
  exact fun _ _ h => ⟨hr h.1, hs h.2⟩

theorem prodMap_zero (X Y Z W : C.Obj) :
    prodMap (0 : Corr X Y) (0 : Corr Z W) = 0 :=
  Corr.ext fun _ z => by
    simp only [prodMap_apply, zero_apply]
    exact (show z = 0 ↔ _ from Prod.ext_iff).symm

theorem map_prod (r : Corr X Y) (s : Corr U V) (L : X.Cut) (M : U.Cut) :
    (r.prodMap s).map (L.prod M) = (r.map L).prod (s.map M) := by
  ext
  simp only [Cut.mem_prod, mem_map, prodMap_apply]
  exact ⟨fun ⟨_, ⟨hx, hu⟩, hr, hs⟩ => ⟨⟨_, hx, hr⟩, _, hu, hs⟩,
    fun ⟨⟨x, hx, hr⟩, u, hu, hs⟩ => ⟨(x,u), ⟨hx, hu⟩, hr, hs⟩⟩

theorem comap_prod (r : Corr X Y) (s : Corr U V) (L : Y.Cut) (M : V.Cut) :
    (r.prodMap s).comap (L.prod M) = (r.comap L).prod (s.comap M) := by
  rw [comap, rev_prodMap, map_prod]; rfl

theorem trans_cut (r : Corr X Y) (s : Corr Y Z) :
    (r ;;ₒ s).cut = ((diag X).prodMap s).map r.cut := by
  ext xz
  simp only [mem_cut, trans_apply, mem_map, prodMap_apply, diag_apply]
  exact ⟨fun ⟨y,h,k⟩ => ⟨(xz.1,y), h, rfl, k⟩,
    fun ⟨xy,h,e,k⟩ => ⟨xy.2, e ▸ h, k⟩⟩

theorem add_def (r s : Corr X Y) :
    r + s = (X.id.prod X.id).corr ;;ₒ r.prodMap s ;;ₒ (Y.fst Y + Y.snd Y).corr := by
  ext x y
  simp only [add_apply, trans_apply, prodMap_apply, Hom.corr_apply]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨_,rfl,(a,b),⟨ha,hb⟩,h⟩
  · rintro ⟨_,rfl,_,⟨ha,hb⟩,h⟩
    exact ⟨_, ha, _, hb, h⟩

theorem neg_def (r : Corr X Y) :
    -r = r ;;ₒ (-Y.id).corr := by
  ext
  simp [neg_apply, trans_apply, neg_eq_iff_eq_neg]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Corr
